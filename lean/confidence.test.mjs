// Run from the Atlas root with node --test lean/confidence.test.mjs.
// All changes are isolated to in-memory copies of an existing, corrected result.
import assert from 'node:assert/strict';
import { test } from 'node:test';
import { publicData, readData, reviewData } from '../scripts/model.mjs';
import { confidenceLabels, confidenceReason, contributions } from '../src/contributions.js';
import { evidenceLink } from '../src/reading.js';
import { leanModules } from './atlas.mjs';
import { signals } from '../src/galaxy/atlas.js';

const atlas = await readData();
const original = atlas.claims.find( ( c ) => c.id === 'C2-P5.6@1' );
const paper = atlas.papers.find( ( p ) => p.id === original.paperId );
const assessment = atlas.reviews.find(
    ( r ) => r.claimId === original.id && r.purpose === 'correctness',
);
const fix = atlas.corrections.find( ( c ) => c.reviewId === assessment.id && c.result === 'pass' );

test( 'N5 separates the estimate, formula, refinement limit and reported experiment', async () => {
    const data = reviewData( atlas );
    const { theory, numerical } = contributions( data, 'N5' );
    assert.deepEqual(
        [ ...theory, ...numerical ].map( ( r ) => [ r.claim.id, r.status ] ),
        [
            [ 'N5-T2.1@1', 'refuted' ],
            [ 'N5-Eq2.5@1', 'supported' ],
            [ 'N5-R2@1', 'inconclusive' ],
            [ 'N5-Fig3@1', 'unchecked' ],
        ],
    );
    const mod = ( await leanModules( data ) ).N5;
    assert.match( confidenceReason( theory[ 0 ] ), /Independent review.*pending/ );
    assert.match( confidenceReason( theory[ 1 ] ), /AI-assisted analytical derivation/ );
    assert.match( evidenceLink( theory[ 0 ].evidence[ 0 ].url, 'counterexample' ), /Source paper/ );
    const target = theory[ 0 ].claim.id;
    assert.deepEqual( Object.keys( mod.steps ), [ target ] );
    assert.equal( mod.steps[ target ].name, 'noUniformBound' );
    assert.equal( theory[ 0 ].evidence.length, 1 );
    assert.equal( theory[ 0 ].evidence[ 0 ].kind, 'counterexample' );
    assert.equal( theory[ 0 ].evidence[ 0 ].artifactSha256, mod.sha256 );
    const edges = data.edges.filter( ( e ) => [ e.from, e.to ].includes( 'N5' ) );
    assert.equal( edges.length, 7 );
    assert(
        edges.every(
            ( e ) =>
                e.kind === 'cites' &&
                data.audits.some(
                    ( a ) =>
                        a.targetId === e.id &&
                        a.result === 'matched' &&
                        a.method === 'primary_bibliography',
                ),
        ),
    );
    assert(
        !data.edges.some( ( e ) => e.kind === 'propagates_issue' && [ e.from, e.to ].includes( target ) ),
    );
    const witness = data.evidence.find( ( e ) => e.claimId === target );
    const hash = witness.artifactSha256;
    witness.artifactSha256 = '0'.repeat( 64 );
    await assert.rejects( leanModules( data ), /artifact mismatch/ );
    witness.artifactSha256 = hash;
    data.claims.find( ( c ) => c.id === target ).assumptions.push( 'Nonnegative weights' );
    await assert.rejects( leanModules( data ), /Changed N5 target/ );
} );

test( 'green shades get darker from checked fix through provisional review to support', async () => {
    const { readFile } = await import( 'node:fs/promises' );
    const css = await readFile( new URL( '../src/assets/article.css', import.meta.url ), 'utf8' );
    const levels = [ 'fixed', 'positive', 'supported' ];
    assert.deepEqual(
        Object.keys( confidenceLabels ).filter( ( k ) => levels.includes( k ) ),
        levels,
    );
    const brightness = ( hex ) => {
        const rgb = hex
            .slice( 1 )
            .match( /../g )
            .map( ( s ) => parseInt( s, 16 ) / 255 );
        const linear = rgb.map( ( v ) => ( v <= 0.04045 ? v / 12.92 : ( ( v + 0.055 ) / 1.055 ) ** 2.4 ) );
        return linear[ 0 ] * 0.2126 + linear[ 1 ] * 0.7152 + linear[ 2 ] * 0.0722;
    };
    const day = levels.map( ( key ) =>
        brightness( css.split( "[data-status='" + key + "'] {" )[ 1 ].match( /#[a-f0-9]{6}/i )[ 0 ] ),
    );
    const night = levels.map( ( key ) => brightness( signals[ key ].color ) );
    for ( const palette of [ day, night ] ) assert( palette[ 0 ] > palette[ 1 ] && palette[ 1 ] > palette[ 2 ] );
    assert( ( day[ 1 ] + 0.05 ) / ( brightness( '#1d352c' ) + 0.05 ) >= 4.5 );
    assert( 1.05 / ( day[ 2 ] + 0.05 ) >= 4.5 );
    assert( ( night[ 2 ] + 0.05 ) / ( brightness( '#10283d' ) + 0.05 ) >= 4.5 );
} );

function fixture() {
    const { researchYearMax, topic, topicStatus, note, formalSystem } = atlas.scope;
    return structuredClone( {
        schemaVersion: atlas.schemaVersion,
        title: atlas.title,
        scope: { researchYearMax, topic, topicStatus, note, formalSystem },
        papers: [ paper ],
        claims: [ { ...original, verdict: 'unreviewed' } ],
        reviews: [],
        corrections: [],
        evidence: [],
    } );
}

function row( data, id = original.id ) {
    return contributions( reviewData( data ), paper.id ).theory.find( ( item ) => item.claim.id === id );
}

function review( result, evidenceIds = [] ) {
    return { ...assessment, result, evidenceIds };
}

function record( kind, id ) {
    return {
        id,
        visibility: 'public',
        claimId: original.id,
        kind,
        status: 'passed',
        summary: 'In-memory test record',
        scope: 'Single claim version',
        url: original.sourceUrl,
    };
}

test( 'an AI assessment can change confidence but cannot authorize a supported verdict', () => {
    const data = fixture();
    assert.equal( confidenceLabels[ row( data ).status ], 'Unchecked' );
    data.reviews.push( review( 'inconclusive' ) );
    assert.equal( confidenceLabels[ row( data ).status ], 'Inconclusive' );
    data.reviews[ 0 ].result = 'pass';
    assert.equal( confidenceLabels[ row( data ).status ], 'Possibly correct' );
    assert.equal( row( data ).claim.verdict, 'unreviewed' );
    data.claims[ 0 ].verdict = 'supported';
    assert.throws( () => publicData( data ), /supported|analytical/i );
} );

test( 'a passing analytical review alone is positive until an explicit supported verdict', () => {
    const data = fixture();
    data.reviews.push( {
        ...review( 'pass' ),
        id: 'test-analytical',
        method: 'analytical',
        purpose: undefined,
    } );
    assert.equal( row( data ).status, 'positive' );
    assert.equal( row( data ).claim.verdict, 'unreviewed' );
    data.claims[ 0 ].verdict = 'supported';
    assert.equal( confidenceLabels[ row( data ).status ], 'Supported' );
} );

test( 'passed analytical evidence confers Supported without editing the verdict', () => {
    const data = fixture();
    data.evidence.push( { ...record( 'analytical', 'analysis' ), status: 'planned' } );
    assert.equal( row( data ).status, 'unchecked' );
    data.evidence[ 0 ].status = 'passed';
    assert.equal( confidenceLabels[ row( data ).status ], 'Supported' );
    assert.equal( row( data ).claim.verdict, 'unreviewed' );
} );

test( 'a separately checked fix leaves the original concern and verdict intact', () => {
    const data = fixture();
    data.reviews.push( review( 'fail' ) );
    assert.equal( confidenceLabels[ row( data ).status ], 'Concern' );
    data.corrections.push( { ...fix, result: 'inconclusive' } );
    assert.equal( row( data ).status, 'concern' );
    data.corrections[ 0 ].result = 'pass';
    const corrected = row( data );
    assert.equal( confidenceLabels[ corrected.status ], 'Possibly correct after fix' );
    assert.equal( corrected.claim.verdict, 'unreviewed' );
    assert.equal( corrected.reviews[ 0 ].result, 'fail' );
    assert.equal( corrected.claim.statement, original.statement );
} );

test( 'only an explicit refutation changes a counterexample concern to Refuted', () => {
    const data = fixture();
    data.evidence.push( record( 'counterexample', 'witness' ) );
    assert.equal( row( data ).status, 'concern' );
    data.claims[ 0 ].verdict = 'refuted';
    assert.throws( () => publicData( data ), /refut|counterexample/i );
    data.reviews.push( review( 'fail', [ 'witness' ] ) );
    assert.equal( row( data ).status, 'refuted' );
    data.corrections.push( { ...fix } );
    data.reviews.push( { ...review( 'pass' ), id: 'test-positive' } );
    assert.equal( confidenceLabels[ row( data ).status ], 'Refuted' );
} );

test( 'a failing review must cite the passed counterexample itself', () => {
    const data = fixture();
    data.claims[ 0 ].verdict = 'refuted';
    data.evidence.push( record( 'counterexample', 'witness' ), {
        ...record( 'counterexample', 'proposal' ),
        status: 'planned',
    } );
    data.reviews.push( review( 'fail', [ 'witness' ] ) );
    assert.equal( row( data ).status, 'refuted' );
    data.reviews[ 0 ].evidenceIds = [ 'proposal' ];
    assert.throws( () => publicData( data ), /refut|counterexample/i );
} );

test( 'a positive review citing the witness cannot stand in for the failing review', () => {
    const data = fixture();
    data.claims[ 0 ].verdict = 'refuted';
    data.evidence.push( record( 'counterexample', 'witness' ) );
    data.reviews.push( review( 'fail' ), { ...review( 'pass', [ 'witness' ] ), id: 'test-positive' } );
    assert.throws( () => publicData( data ), /refut|counterexample/i );
} );

test( 'the refutation explanation shows the cited counterexample even when another is listed first', () => {
    const data = fixture();
    data.claims[ 0 ].verdict = 'refuted';
    data.evidence.push( record( 'counterexample', 'earlier' ), {
        ...record( 'counterexample', 'cited' ),
        summary: 'Reviewed construction',
    } );
    data.reviews.push( review( 'fail', [ 'cited' ] ) );
    assert.equal( confidenceReason( row( data ) ), 'Reviewed construction' );
} );

test( 'refutation stays with its exact version and rejects a cross-version review', () => {
    const data = fixture();
    const id = original.id.replace( /@1$/, '@2' );
    data.claims.push( { ...original, id, version: 2, verdict: 'unreviewed' } );
    data.claims[ 0 ].verdict = 'refuted';
    data.evidence.push( record( 'counterexample', 'witness' ) );
    data.reviews.push( review( 'fail', [ 'witness' ] ) );
    assert.equal( row( data ).status, 'refuted' );
    assert.equal( row( data, id ).status, 'unchecked' );
    data.reviews.push( { ...review( 'fail', [ 'witness' ] ), id: 'test-v2', claimId: id } );
    assert.throws( () => publicData( data ), /another claim version/i );
} );

test( 'a passed Lean record cannot rely on sorryAx even with noSorry set', () => {
    const data = fixture();
    data.evidence.push( {
        ...record( 'formal', 'test-formal' ),
        command: 'lean Example.lean',
        environment: 'Lean 4',
        artifactSha256: 'a'.repeat( 64 ),
        fidelity: 'checked',
        noSorry: true,
        axioms: [ 'propext', 'Classical.choice', 'Quot.sound' ],
    } );
    assert.equal( row( data ).status, 'lean' );
    for ( const name of [ 'sorryAx', 'Lean.sorryAx', ' sorryAx ' ] ) {
        data.evidence[ 0 ].axioms = [ 'propext', name ];
        assert.throws( () => publicData( data ), /sorryAx/ );
    }
} );
