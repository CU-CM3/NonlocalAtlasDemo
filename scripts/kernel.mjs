import assert from 'node:assert/strict';
import { lstatSync } from 'node:fs';
import { join } from 'node:path';
import { crc32 } from 'node:zlib';
import { read, root, syncEntries } from '../kernel/scripts/modules.mjs';
import {
    hash,
    modulePath,
    completeReview,
    declarationScope,
    proofIndex,
} from '../kernel/scripts/records.mjs';
import { inputs, verifyReport, sources } from '../kernel/scripts/report.mjs';

export const catalogName = 'data/kernel.json';
export const archiveName = 'data/NonlocalKernel.zip';

// The allowlist is determined by the two checked Lean entry points and a
// small, fixed set of build files. Never walk the checkout while publishing.
const extra = [
    '.gitignore',
    'README.md',
    'audit.json',
    'tests/audit.test.mjs',
    'Examples/Client/lean-toolchain',
    'Examples/Client/Client.lean',
    'Examples/Client/lakefile.toml',
    'Examples/Client/lake-manifest.json',
];

export function packageFiles( release ) {
    const names = [ ...inputs(), ...extra ].sort();
    assert.equal( release.schema, 1 );
    assert.deepEqual( Object.keys( release.files ).sort(), names, 'Kernel release file list changed' );
    const files = new Map();
    for ( const name of [ ...names, 'release.json' ] ) {
        const parts = name.split( '/' );
        for ( let i = 1; i <= parts.length; i++ ) {
            const meta = lstatSync( join( root, ...parts.slice( 0, i ) ) );
            assert(
                i < parts.length ? meta.isDirectory() : meta.isFile(),
                'Invalid snapshot path ' + name,
            );
        }
        const body = read( name );
        if ( name !== 'release.json' ) {
            assert.equal( hash( body ), release.files[ name ], 'Edited kernel file ' + name );
        }
        files.set( name, body );
    }
    return files;
}

// Portable stored ZIP, with fixed dates, UTF-8 names and no comments or
// extra fields. Every entry remains directly inspectable by the privacy check.
export function makeZip( files ) {
    const pieces = [];
    const directory = [];
    let offset = 0;
    for ( const [ name, text ] of files ) {
        assert.match( name, /^[a-zA-Z0-9_.-]+(?:\/[a-zA-Z0-9_.-]+)*$/ );
        assert( name.split( '/' ).every( ( part ) => part !== '..' && part !== '.' ) );
        const filename = Buffer.from( 'NonlocalKernel/' + name );
        const body = Buffer.from( text );
        const entry = Buffer.alloc( 30 );
        entry.writeUInt32LE( 0x04034b50, 0 );
        entry.writeUInt16LE( 20, 4 );
        entry.writeUInt16LE( 0x0800, 6 );
        entry.writeUInt16LE( 33, 12 ); // 1980-01-01
        entry.writeUInt32LE( crc32( body ), 14 );
        entry.writeUInt32LE( body.length, 18 );
        entry.writeUInt32LE( body.length, 22 );
        entry.writeUInt16LE( filename.length, 26 );
        const central = Buffer.alloc( 46 );
        central.writeUInt32LE( 0x02014b50, 0 );
        central.writeUInt16LE( 20, 4 );
        entry.copy( central, 6, 4 );
        central.writeUInt32LE( offset, 42 );
        directory.push( central, filename );
        pieces.push( entry, filename, body );
        offset += entry.length + filename.length + body.length;
    }
    const footer = Buffer.alloc( 22 );
    const table = Buffer.concat( directory );
    footer.writeUInt32LE( 0x06054b50, 0 );
    footer.writeUInt16LE( files.size, 8 );
    footer.writeUInt16LE( files.size, 10 );
    footer.writeUInt32LE( table.length, 12 );
    footer.writeUInt32LE( offset, 16 );
    return Buffer.concat( [ ...pieces, table, footer ] );
}

export function kernelBundle( atlas ) {
    syncEntries();
    const release = JSON.parse( read( 'release.json' ) );
    const receipt = JSON.parse( read( 'audit.json' ) );
    const targets = JSON.parse( read( 'targets.json' ) );
    verifyReport( receipt, targets, atlas );
    assert.equal( release.digest, receipt.digest, 'Different Lean receipt in release' );
    const files = packageFiles( release );
    const archive = makeZip( files );
    const { toolchain, version, mathlib, leanCommit, counts, digest } = receipt;
    const byClaim = {};
    const scopes = { full: 0, step: 0, model: 0, experiment: 0, counterexample: 0 };
    for ( const [ id, target ] of Object.entries( targets ) ) {
        assert( Object.hasOwn( scopes, target.kind ) );
        byClaim[ id ] = { kind: target.kind, names: [] };
        scopes[ target.kind ]++;
    }
    const declarations = receipt.declarations.map(
        ( { name, module, kind, start, end, requires, axioms, claim, signature } ) => {
            if ( claim ) byClaim[ claim ].names.push( name );
            return {
                name,
                module,
                kind,
                start,
                end,
                requires,
                axioms,
                claim,
                signature,
                scope: claim ? declarationScope( claim, name ) : undefined,
            };
        },
    );
    assert.equal( Object.keys( byClaim ).length, counts.targets );
    for ( const [ id, row ] of Object.entries( byClaim ) ) {
        byClaim[ id ] = proofIndex( id, row.names );
        assert.equal( byClaim[ id ].kind, row.kind );
    }
    const modules = Object.fromEntries(
        Object.entries( sources() ).map( ( [ name, source ] ) => {
            const filename = modulePath( name );
            return [ name, { filename, source, sha256: receipt.files[ filename ] } ];
        } ),
    );
    const catalog = JSON.stringify( { schema: 1, digest, modules, declarations } ) + '\n';
    const index = {
        schema: 1,
        toolchain,
        version,
        mathlib,
        leanCommit,
        digest,
        counts,
        scopes,
        byClaim,
        catalogSha256: hash( catalog ),
        archiveSha256: hash( archive ),
        archiveBytes: archive.length,
    };
    // Only declarations with a separate statement review bound to the exact
    // edition, claim fingerprint and proof inputs enter the formal record.
    const evidence = [];
    for ( const [ claimId, target ] of Object.entries( targets ) ) {
        if ( target.kind !== 'full' ) continue;
        const review = completeReview( claimId );
        const d = declarations.find( ( item ) => item.name === review.name );
        assert( d?.claim === claimId && d.kind === 'theorem' );
        const file = modules[ d.module ];
        evidence.push( {
            id: 'proof-' + claimId.replace( '@', '-v' ),
            visibility: 'public',
            claimId,
            kind: 'formal',
            status: 'passed',
            scope: review.correspondence,
            summary:
                'Lean checked ' +
                d.name +
                ( atlas.claims.find( ( c ) => c.id === claimId ).extractionStatus ===
                'repaired_statement'
                    ? '. The proof covers the Atlas revision, including its added assumptions.'
                    : '. The statement and assumptions were matched to this edition.' ),
            url:
                'https://github.com/CU-CM3/NonlocalAtlasDemo/blob/' +
                review.revision +
                '/kernel/' +
                file.filename +
                '#L' +
                d.start +
                '-L' +
                d.end,
            command: 'node scripts/audit.mjs',
            environment: toolchain + ' · Mathlib ' + mathlib,
            artifactSha256: file.sha256,
            noSorry: true,
            fidelity: 'checked',
            axioms: d.axioms,
        } );
    }
    return { index, catalog, archive, evidence };
}
