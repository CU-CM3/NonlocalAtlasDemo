import assert from 'node:assert/strict';
import test from 'node:test';
import { readFileSync } from 'node:fs';
import {
    claimQuery,
    followsDependencies,
    indexCatalog,
    kernelHref,
    proofRecord,
    validIndex,
} from '../src/kernel.js';
import { createPageIndex } from '../src/router/index.js';
import { indexResults, findResults, exportResults } from '../src/result-search.js';
import { readSearchLocation, searchHref } from '../src/search-location.js';
import { packetPrompt, researchPacket } from '../src/research-packet.js';
import { previewPacket } from '../src/packet-import.js';

const read = ( path ) => JSON.parse( readFileSync( new URL( '../dist/data/' + path, import.meta.url ) ) );
const atlas = read( 'public.json' );
const kernel = atlas.kernel;
const catalog = indexCatalog( kernel, read( 'kernel.json' ) );
const base = 'https://example.org/atlas/';
const id = 'S02-lemma-1@1';
const second = 'Applications.S02.uniformSpectralError';

test( 'Old or malformed evidence indexes cannot look like an empty set of proofs', () => {
    assert( validIndex( atlas ) );
    assert( !validIndex( { ...atlas, kernel: null } ) );
    for ( const corrupt of [
        ( k ) => delete k.counts,
        ( k ) => k.counts.targets++,
        ( k ) => ( k.byClaim[ id ].kind = 'unknown' ),
        ( k ) => k.byClaim[ id ].names.push( second ),
        ( k ) => delete k.archiveSha256,
        ( k ) => delete k.scopes.model,
    ] ) {
        const k = structuredClone( kernel );
        corrupt( k );
        assert( !validIndex( { ...atlas, kernel: k } ) );
    }
} );

test( 'Exact paper IDs win over unrelated paper names, formulas and DOI fragments', () => {
    const papers = new Map( atlas.papers.map( ( p ) => [ p.id, p ] ) );
    const rows = atlas.claims.map( ( claim ) => ( {
        paper: papers.get( claim.paperId ),
        search: 'p1 p10 m1 s02 diffusion',
    } ) );
    for ( const code of [ 'P1', 'M1', 'S02' ] ) {
        const found = rows.filter( claimQuery( code.toLowerCase() + ' diffusion', papers ) );
        assert( found.length );
        assert( found.every( ( row ) => row.paper.id === code ) );
        assert.equal( found.length, rows.filter( ( row ) => row.paper.id === code ).length );
    }
} );

test( 'A shared dependency link follows real direct uses starting at the displayed theorem', () => {
    const root = 'Applications.N3.meanCompact';
    const child = 'Applications.N3.meanPoincare';
    const href = new URL( kernelHref( 'N3-l3-4@1', root, [ child ] ), base );
    assert.deepEqual( href.searchParams.getAll( 'via' ), [ child ] );
    assert( followsDependencies( catalog, root, [ child ] ) );
    assert( !followsDependencies( catalog, root, [ second ] ) );
    assert( !followsDependencies( catalog, root, [ child, root ] ) );
    assert( !followsDependencies( catalog, child, [ 'Missing' ] ) );
} );

test( 'Search, comparison and packet round trip carry typed Lean links outside the verdict', () => {
    const index = createPageIndex( atlas );
    const rows = indexResults( atlas, index );
    const query = findResults( rows, { query: second } );
    assert.deepEqual(
        query.map( ( row ) => row.claim.id ),
        [ id ],
    );
    const filters = { leanOnly: true };
    const found = findResults( rows, filters );
    assert.equal( new Set( found.map( ( row ) => row.claim.id ) ).size, kernel.counts.targets );
    assert( found.some( ( row ) => row.status !== 'lean' ) );
    assert( readSearchLocation( searchHref( 'results', filters ) ).filters.leanOnly );
    assert( !readSearchLocation( '#papers?withLean=1' ).filters.leanOnly );
    const pair = index.resolve( '#compare/theory/S02-lemma-1%401/theory/E8-t2-6%401' ).results;
    const exported = exportResults( query, filters, base );
    const packet = researchPacket( pair, base );
    const proof = proofRecord( kernel, id );
    assert.deepEqual( exported.results[ 0 ].lean, proof );
    assert.deepEqual( packet.results[ 0 ].lean, proof );
    assert.equal( proof.receipt, kernel.digest );
    assert.equal(
        new URL( proof.declarations.find( ( d ) => d.name === second ).href, base ).searchParams.get(
            'declaration',
        ),
        second,
    );
    assert( packetPrompt( packet ).includes( second ) );
    assert.deepEqual( previewPacket( packet, rows, [], base ).changes, [] );
    const changed = structuredClone( packet );
    changed.results[ 0 ].lean.receipt = 'old';
    const preview = previewPacket( changed, rows, [], base );
    assert.deepEqual( preview.changes[ 0 ].fields, [ 'Lean evidence' ] );
    assert.equal( preview.additions[ 0 ].lean.receipt, kernel.digest );
    delete changed.results[ 0 ].lean;
    assert.deepEqual( previewPacket( changed, rows, [], base ).changes, [] );
    const unmatched = rows.find( ( row ) => !row.lean.kind );
    assert.equal( unmatched.lean.label, 'No Lean verification' );
    assert.deepEqual( unmatched.lean.declarations, [] );
} );
