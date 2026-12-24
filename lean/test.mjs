// Run after building the demo, in either checkout.
import { readFile } from 'node:fs/promises';
import assert from 'node:assert/strict';
import { test } from 'node:test';
import { leanModules, papers } from './atlas.mjs';

const atlas = JSON.parse( await readFile( new URL( '../dist/data/public.json', import.meta.url ) ) );
const first = 'C2-T3.1@1';

test( '23 versioned proof steps have distinct declarations and do not grant a verdict', async () => {
    const original = structuredClone( atlas.evidence );
    const modules = await leanModules( atlas );
    assert.deepEqual( atlas.evidence, original );
    const standalone = { ...atlas, evidence: [] };
    assert.deepEqual( await leanModules( standalone ), modules );
    assert.deepEqual( standalone.evidence, [] );
    assert.deepEqual( modules, atlas.leanModules );
    const mapped = [];
    for ( const id of papers ) {
        const { source, steps } = modules[ id ];
        assert.equal(
            new Set( Object.values( steps ).map( ( s ) => s.name ) ).size,
            Object.keys( steps ).length,
        );
        for ( const [ key, step ] of Object.entries( steps ) ) {
            mapped.push( key );
            const code = source.slice( step.start, step.stop );
            assert( code.startsWith( 'theorem ' + step.name + ' ' ) );
            assert( code.endsWith( '#print axioms ' + step.name ) );
            assert.equal( code.match( /^theorem /gm ).length, 1 );
            for ( const text of [ step.summary, step.pending, step.summaryZh, step.pendingZh ] ) {
                assert( text.trim() );
            }
        }
    }
    assert.equal( mapped.length, 23 );
    const expected = atlas.claims.filter(
        ( c ) => papers.includes( c.paperId ) && c.claimKind === 'theorem',
    );
    assert.deepEqual( mapped.sort(), expected.map( ( c ) => c.id ).sort() );
    // The five earlier modules must never grant a full verdict. The
    // separate kernel may prove the same version with a different source.
    for ( const id of mapped ) {
        const formal = atlas.evidence.filter( ( e ) => e.kind === 'formal' && e.claimId === id );
        const proof = atlas.kernel?.byClaim?.[ id ];
        assert.equal( formal.length, proof?.kind === 'full' ? 1 : 0 );
        for ( const e of formal ) {
            assert.match( e.url, /\/kernel\/NonLocalLib\/Application\/[^/]+\.lean#L\d+-L\d+$/ );
            assert.match( proof.primary, /^NonLocalLib\.Application\./ );
            assert( e.summary.startsWith( 'Lean checked ' + proof.primary + '. ' ) );
            assert.equal( e.fidelity, 'checked' );
            assert.equal( e.noSorry, true );
            assert.equal( e.status, 'passed' );
        }
    }
    assert( !mapped.includes( 'N3-interior-demo@1' ) );
    assert( !JSON.stringify( modules ).includes( 'PRIVATE_CANARY' ) );
} );

test( 'reject missing public records, renumbered claims, different versions and source substitutions', async () => {
    const claims = atlas.claims;
    await assert.rejects(
        leanModules( { ...atlas, claims: claims.filter( ( c ) => c.id !== first ) } ),
        /missing public claim/,
    );
    for ( const patch of [
        { version: 2 },
        { paperId: 'N2' },
        { number: 'Theorem 4.1' },
        { sourceUrl: 'https://example.org' },
        { sourceVersion: '2013 published edition' },
        { claimKind: 'lemma' },
    ] ) {
        const changed = claims.map( ( c ) => ( c.id === first ? { ...c, ...patch } : c ) );
        await assert.rejects( leanModules( { ...atlas, claims: changed } ), /Wrong edition/ );
    }
    const papers = atlas.papers.map( ( p ) =>
        p.id === 'N3' ? { ...p, sourceSha256: '0'.repeat( 64 ) } : p,
    );
    await assert.rejects( leanModules( { ...atlas, papers } ), /Wrong edition description/ );
} );
