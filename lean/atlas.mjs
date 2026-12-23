import { readFile, lstat } from 'node:fs/promises';
import { createHash } from 'node:crypto';
import assert from 'node:assert/strict';
import { notes } from './notes.mjs';

const editions = {
    C2: [
        2011,
        'https://ora.ox.ac.uk/objects/uuid%3A5d9607c1-46cb-48a5-b448-e3079cd04fec/files/mece8c9c0317b56e1cb9f4763c3c8344b',
    ],
    N2: [ 2014, 'https://archive.ymsc.tsinghua.edu.cn/pacm_download/192/8699-td14sinum.pdf' ],
    S02: [ 2016, 'https://www.columbia.edu/~qd2125/Res/dy16sinum.pdf' ],
    N3: [ 2017, 'https://www.columbia.edu/~qd2125/Res/ttd17amc.pdf' ],
    S12: [ 2020, 'https://arxiv.org/pdf/2001.00649v2' ],
};
export const papers = Object.keys( editions );
editions.N5 = [ 2019, 'https://www.sciencedirect.com/science/article/pii/S004578251830402X' ];
export const allModules = Object.keys( editions );
// Fingerprints of the two reviewed catalog descriptions (Chinese and English).
// They include any original PDF digest available in the catalog.
const fingerprints = {
    N5: [ '586dc1870eded96adce889e789759be76154658768d388a05451af72f4b8367c' ],
    C2: [
        'e719cc2eb1464fc842757d3d246f5b1c5a49dd0e5cb72c1527d51d7265a8ec1c',
        '9023036a7e6ba9576f960aa30d5746572b66c7b4cd2b9516ec2b5222ef94a539',
    ],
    N2: [
        'd0bc206b36832e915400c86227afcad152534f5d83837f5828fcc3eff7c19a62',
        'bd1ea23f4f9fef4747f02f5ed1d13d66586e00d8ef5b9a12e38e83853603aa22',
    ],
    S02: [
        '39baf088698494c75734c03ca4ca3e5b42aa3e5fb0d3ad6fa11148cab8e8ee7a',
        '9564ca52c2c3d70661fc81edb9ee7f6715984a685507466bab349e056115a830',
    ],
    N3: [
        '656a6de0c4d8880b18af08b9b876d51c0b638e01f67e5a4661d873bf58833b52',
        '3916661b31649b991d45c07698528343bf53536282eea6e3843ed7160c90c36a',
    ],
    S12: [
        '8f71ba94283288dd84e1d235aa26647fb7e4315c20d65105c206249d99d0be82',
        '06888a6e07f4938b2499bf7f61e29860c4e8e4a0855866f799e56982c25fd462',
    ],
};
export const axioms = [ 'propext', 'Classical.choice', 'Quot.sound' ];
export const toolchain = 'leanprover/lean4:v4.22.0-rc3';
export const mathlib = '68bc12adcc1f725a42c969d4cd2d46af1c71f7c8';

async function read( name ) {
    const url = new URL( name, import.meta.url );
    assert( ( await lstat( url ) ).isFile(), name );
    return ( await readFile( url, 'utf8' ) ).replaceAll( '\r\n', '\n' );
}

export async function readModule( id ) {
    assert( allModules.includes( id ) );
    assert( ( await lstat( new URL( 'Nonlocal', import.meta.url ) ) ).isDirectory() );
    const source = await read( 'Nonlocal/' + id + '.lean' );
    const sha256 = createHash( 'sha256' ).update( source ).digest( 'hex' );
    const steps = {};
    const chunks = source.split( /^-- claim: /m ).slice( 1 );
    for ( const chunk of chunks ) {
        const claimId = chunk.split( '\n' )[ 0 ];
        assert( claimId.startsWith( id + '-' ) && Object.hasOwn( notes, claimId ), claimId );
        assert( !steps[ claimId ], 'Duplicate ' + claimId );
        const match = chunk.match( /\ntheorem (\w+) [\s\S]*?\n#print axioms \1\b/ );
        assert( match, 'Missing declaration or axiom audit for ' + claimId );
        const [ summary, pending, summaryZh, pendingZh ] = notes[ claimId ];
        const start =
            source.indexOf( '-- claim: ' + claimId + '\n' ) +
            ( '-- claim: ' + chunk.slice( 0, match.index + 1 ) ).length;
        const stop = start + match[ 0 ].trim().length;
        steps[ claimId ] = { name: match[ 1 ], start, stop, summary, pending, summaryZh, pendingZh };
    }
    assert.deepEqual(
        Object.keys( steps ).sort(),
        Object.keys( notes )
            .filter( ( k ) => k.startsWith( id + '-' ) )
            .sort(),
    );
    return { source, sha256, steps };
}

// The original five papers have partial proof steps. The optional N5 module
// checks a counterexample. It must never appear as a proof of the estimate.
function verifyCounterexample( atlas, claim, mod ) {
    const target = JSON.stringify( [ claim.statement, claim.assumptions, claim.scope, claim.locator ] );
    assert.equal(
        createHash( 'sha256' ).update( target ).digest( 'hex' ),
        '3ea034d21a786b66c74ec89a8b60a0ca4c35d31ec00d8d139feb02fe59ae4dd4',
        'Changed N5 target requires a new claim version and review',
    );
    const evidence = atlas.evidence.find( ( e ) => e.id === 'N5-counterexample@1' );
    assert(
        claim.verdict === 'refuted' &&
            evidence?.claimId === claim.id &&
            evidence.kind === 'counterexample' &&
            evidence.status === 'passed' &&
            evidence.noSorry === true &&
            evidence.artifactSha256 === mod.sha256 &&
            !atlas.evidence.some(
                ( e ) => e.claimId === claim.id && e.kind === 'formal' && e.status === 'passed',
            ),
        'N5 counterexample scope or artifact mismatch',
    );
    assert.deepEqual( evidence.axioms, axioms, claim.id );
    assert(
        atlas.reviews.some(
            ( r ) =>
                r.claimId === claim.id &&
                r.result === 'fail' &&
                r.method === 'analytical' &&
                r.evidenceIds.includes( evidence.id ),
        ),
        'Missing N5 counterexample review',
    );
}

export async function leanModules( atlas ) {
    const audit = JSON.parse( await read( 'audit.json' ) );
    assert.equal( ( await read( 'lean-toolchain' ) ).trim(), toolchain );
    assert( ( await read( 'lakefile.toml' ) ).includes( 'rev = "' + mathlib + '"' ) );
    assert.equal( audit.toolchain, toolchain );
    assert.equal( audit.mathlib, mathlib );
    const result = {};
    for ( const id of allModules ) {
        const [ year, url ] = editions[ id ];
        const paper = atlas.papers.find( ( p ) => p.id === id );
        if ( id === 'N5' && !paper ) continue; // Original Chinese collection.
        assert(
            paper?.tier === ( id === 'N5' ? 'secondary' : 'core' ) && paper.versionYear === year,
            'Source paper mismatch: ' + id,
        );
        const mod = await readModule( id );
        const record = audit.modules[ id ];
        assert.equal( record.sha256, mod.sha256, 'Recheck modified Lean source: ' + id );
        for ( const [ key, step ] of Object.entries( mod.steps ) ) {
            const c = atlas.claims.find( ( c ) => c.id === key );
            const number = key
                .split( '@' )[ 0 ]
                .slice( id.length + 1 )
                .replace( /^(theorem-|[tT])/, '' )
                .replaceAll( '-', '.' );
            assert(
                c?.paperId === id &&
                    c.claimKind === 'theorem' &&
                    c.number === 'Theorem ' + number &&
                    c.sourceUrl === url &&
                    key.endsWith( '@' + c.version ),
                'Wrong edition or missing public claim: ' + key,
            );
            const edition = JSON.stringify( [
                paper.doi,
                paper.versionYear,
                paper.versionLabel,
                paper.sourceSha256,
                c.sourceVersion,
                c.sourceUrl,
            ] );
            const fingerprint = createHash( 'sha256' ).update( edition ).digest( 'hex' );
            assert( fingerprints[ id ].includes( fingerprint ), 'Wrong edition description: ' + key );
            assert.deepEqual( record.declarations[ step.name ], axioms, key );
            if ( id === 'N5' ) verifyCounterexample( atlas, c, mod );
        }
        result[ id ] = { ...mod, toolchain, mathlib, axioms };
    }
    return result;
}
