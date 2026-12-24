import assert from 'node:assert/strict';
import { test } from 'node:test';
import { readFileSync } from 'node:fs';
import { crc32 } from 'node:zlib';
import { createServer } from '../scripts/serve.mjs';
import {
    archiveName,
    catalogName,
    kernelBundle,
    makeZip,
    packageFiles,
} from '../scripts/kernel.mjs';
import { hash } from '../kernel/scripts/records.mjs';
import {
    addressMatches,
    excerpt,
    indexCatalog,
    matchDeclaration,
    kernelHref,
    proofScopes,
    scopeNote,
    sourceLines,
    targetProof,
} from '../src/kernel.js';

const bytes = ( path ) => readFileSync( new URL( '../' + path, import.meta.url ) );
const read = ( path ) => JSON.parse( bytes( path ) );
const atlas = read( 'dist/data/public.json' );
const receipt = read( 'kernel/audit.json' );
const kernel = atlas.kernel;
const targets = read( 'kernel/targets.json' );
const content = read( 'dist/' + catalogName );
const catalog = indexCatalog( kernel, content );

test( 'Every displayed proof comes from the pinned receipt for one exact Atlas result version', () => {
    assert.deepEqual( kernel.counts, receipt.counts );
    assert.equal( kernel.digest, receipt.digest );
    assert.deepEqual( Object.keys( kernel.byClaim ).sort(), Object.keys( targets ).sort() );
    const labels = new Map( atlas.claims.map( ( c ) => [ c.id, c ] ) );
    let mapped = 0;
    for ( const [ id, row ] of Object.entries( kernel.byClaim ) ) {
        const c = labels.get( id );
        assert.equal( c.paperId, targets[ id ].paperId );
        assert.equal( row.kind, targets[ id ].kind );
        assert.ok( proofScopes[ row.kind ] );
        for ( const name of row.names ) {
            const d = catalog.declarations.get( name );
            assert.equal( d.claim, id );
            assert.equal( d.kind, 'theorem' );
            assert.ok( scopeNote( catalog, d ) );
            const proof = excerpt( catalog, d );
            assert.match( proof, /(?:theorem|lemma)\s/ );
            assert.equal(
                excerpt( catalog, d, true ),
                bytes( 'kernel/' + catalog.modules.get( d.module ).filename )
                    .toString()
                    .replaceAll( '\r\n', '\n' ),
            );
            assert.ok(
                d.axioms.every( ( name ) =>
                    [ 'propext', 'Classical.choice', 'Quot.sound' ].includes( name ),
                ),
            );
            mapped++;
        }
    }
    assert.equal( mapped, receipt.counts.mappedTheorems );
    for ( const file of Object.values( atlas.leanModules ) ) {
        for ( const id of Object.keys( file.steps ) ) assert.ok( targetProof( kernel, id ), id );
    }
    assert.equal( targetProof( kernel, 'N5-T2.1@1' ), null );
    assert.equal( labels.has( 'N5-T2.1@1' ), false );
    assert.equal(
        [ ...labels.values() ].some( ( row ) => row.verdict === 'refuted' ),
        false,
    );
    assert.equal(
        Object.keys( kernel.byClaim ).some( ( key ) => key.startsWith( 'N5-' ) ),
        false,
    );
    assert.equal( targetProof( kernel, 'N3-interior-demo@1' ).kind, 'experiment' );
    assert.equal( targetProof( kernel, 'N5-T2.1@2' ), null );
    assert.equal( targetProof( kernel, '__proto__' ), null );
    assert.equal( targetProof( kernel, 'constructor' ), null );
    assert.equal( targetProof( undefined, 'C2-T3.1@1' ), null );
} );

test( 'Lean metadata never grants an Atlas verdict or changes its evidence', () => {
    const snapshot = structuredClone( {
        claims: atlas.claims,
        reviews: atlas.reviews,
        evidence: atlas.evidence,
    } );
    const rebuilt = kernelBundle( atlas );
    assert.deepEqual( rebuilt.index, kernel );
    assert.deepEqual( JSON.parse( rebuilt.catalog ), content );
    assert.deepEqual( snapshot, {
        claims: atlas.claims,
        reviews: atlas.reviews,
        evidence: atlas.evidence,
    } );
    const changed = structuredClone( atlas );
    changed.claims.find( ( c ) => c.id === 'C2-T3.1@1' ).assumptions.push( 'Additional assumption' );
    assert.throws( () => kernelBundle( changed ), /changed for/ );
} );

test( 'Target and declaration stay paired across search and addresses', () => {
    const pair = targetProof( kernel, 'S02-lemma-1@1' );
    const name = 'NonLocalLib.Application.S02.uniformSpectralError';
    assert.equal( matchDeclaration( pair, name ), name );
    assert.equal( matchDeclaration( pair, 'S02 uniformspectral' ), name );
    assert.equal( matchDeclaration( pair, '' ), pair.names[ 0 ] );
    assert( addressMatches( kernel, 'S02-lemma-1@1', name ) );
    assert( !addressMatches( kernel, 'N5-T2.1@1', name ) );
    assert( !addressMatches( kernel, 'S02-lemma-1@2', name ) );
    assert( !addressMatches( kernel, 'S02-lemma-1@1', 'Unknown' ) );
    for ( const [ id, row ] of Object.entries( kernel.byClaim ) ) {
        for ( const choice of row.names ) {
            const url = new URL( kernelHref( id, choice ), 'https://example.org/' );
            const params = url.searchParams;
            assert.equal( params.get( 'declaration' ), choice );
            assert.equal( params.get( 'lean' ), id );
            assert( addressMatches( kernel, params.get( 'lean' ), params.get( 'declaration' ) ) );
        }
    }
} );

test( 'Types include binders outside the displayed proof excerpt', () => {
    for ( const d of receipt.declarations ) {
        assert.equal( catalog.declarations.get( d.name ).signature, d.signature );
    }
    const incomplete = structuredClone( content );
    delete incomplete.declarations[ 0 ].signature;
    assert.throws( () => indexCatalog( kernel, incomplete ), /checked type/ );
} );

test( 'The public bundle and the release cannot silently disagree', () => {
    assert.equal( hash( bytes( 'dist/' + catalogName ) ), kernel.catalogSha256 );
    assert.equal( hash( bytes( 'dist/' + archiveName ) ), kernel.archiveSha256 );
    assert.throws( () => indexCatalog( kernel, { ...content, digest: 'stale' } ), /versions/ );
    const swapped = structuredClone( content );
    swapped.declarations.find( ( d ) => d.claim ).claim = 'C2-missing@1';
    assert.throws( () => indexCatalog( kernel, swapped ) );
    const wrong = structuredClone( content );
    wrong.declarations.find( ( d ) => d.claim ).start++;
    assert.throws( () => indexCatalog( kernel, wrong ), /range/ );
    const release = read( 'kernel/release.json' );
    release.files[ 'private/report.pdf' ] = 'unused';
    assert.throws( () => packageFiles( release ), /file list/ );
    assert.throws( () => makeZip( new Map( [ [ '../escape', 'x' ] ] ) ) );
} );

test( 'UTF-8 display, selected lines and dependency links preserve the actual Lean source', () => {
    let count = 0;
    for ( const d of catalog.declarations.values() ) {
        const code = excerpt( catalog, d );
        const lines = sourceLines( code, d.start );
        assert.equal( lines[ 0 ].number, d.start );
        assert.equal( lines.at( -1 ).number, d.end );
        assert.equal( lines.map( ( l ) => l.tokens.map( ( t ) => t.text ).join( '' ) ).join( '\n' ), code );
        for ( const name of d.requires ) {
            assert.ok( catalog.children.get( name ).includes( d.name ) );
            count++;
        }
    }
    assert.ok( count );
    const href = kernelHref(
        'N3-interior-demo@1',
        'NonLocalLib.Application.N3Interior.interiorDemo',
    );
    const params = new URL( href, 'https://example.org/project/' ).searchParams;
    assert.equal( params.get( 'lean' ), 'N3-interior-demo@1' );
    assert.equal( params.get( 'declaration' ), 'NonLocalLib.Application.N3Interior.interiorDemo' );
} );

test( 'The downloadable ZIP contains precisely the portable snapshot and intact file contents', () => {
    const data = bytes( 'dist/' + archiveName );
    const files = packageFiles( read( 'kernel/release.json' ) );
    assert.deepEqual( makeZip( files ), data );
    const names = new Set();
    let position = 0;
    while ( data.readUInt32LE( position ) === 0x04034b50 ) {
        assert.equal( data.readUInt16LE( position + 8 ), 0 );
        const checksum = data.readUInt32LE( position + 14 );
        const length = data.readUInt32LE( position + 18 );
        const size = data.readUInt16LE( position + 26 );
        const start = position + 30;
        const name = data.subarray( start, start + size ).toString();
        assert.match( name, /^NonLocalLib\// );
        assert.doesNotMatch( name, /(?:\.scratch|\.lake|\.git\/|\.pdf|\.olean|\.env|private)/i );
        const relative = name.slice( 'NonLocalLib/'.length );
        assert.ok( !names.has( relative ) );
        names.add( relative );
        const payload = data.subarray( start + size, start + size + length );
        assert.equal( crc32( payload ), checksum );
        assert.equal( payload.toString(), files.get( relative ) );
        position = start + size + length;
    }
    assert.deepEqual( names, new Set( files.keys() ) );
    assert.equal( data.readUInt32LE( position ), 0x02014b50 );
    assert.equal( data.readUInt32LE( data.length - 22 ), 0x06054b50 );
    assert.equal( data.readUInt16LE( data.length - 12 ), names.size );
    assert.equal( data.readUInt32LE( data.length - 6 ), position );
} );

test( 'Local server exposes release assets only, without opening raw repository paths', async ( t ) => {
    const server = createServer();
    await new Promise( ( resolve ) => server.listen( 0, '127.0.0.1', resolve ) );
    t.after( () => new Promise( ( resolve ) => server.close( resolve ) ) );
    const get = ( name ) => fetch( 'http://127.0.0.1:' + server.address().port + '/' + name );
    const archive = await get( archiveName );
    assert.equal( archive.headers.get( 'Content-Type' ), 'application/zip' );
    assert.equal( hash( Buffer.from( await archive.arrayBuffer() ) ), kernel.archiveSha256 );
    const json = await get( catalogName );
    assert.equal( json.status, 200 );
    assert.deepEqual( await json.json(), content );
    for ( const path of [
        'kernel/audit.json',
        'kernel/NonLocalLib/Application/C2.lean',
        'src/data/atlas.json',
        'kernel/.scratch/constants.json',
        '.git/config',
    ] ) {
        assert.equal( ( await get( path ) ).status, 404 );
    }
} );
