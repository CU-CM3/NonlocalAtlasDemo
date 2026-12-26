import assert from 'node:assert/strict';
import test from 'node:test';
import { readFileSync } from 'node:fs';
import { hash } from '../kernel/scripts/records.mjs';
import { numericalEdition, replayBundle } from '../scripts/replications.mjs';
import { publicData, readData, validate } from '../scripts/model.mjs';
import {
    studies,
    studyFile,
    studyUrl,
    readStudies,
    checkInterior,
    interiorId,
    interiorUrl,
    archiveHref,
    recordedStudy,
    isStudyRecord,
} from '../src/numerical.js';
import { runStudy } from '../src/replications.js';
import { matchesDigest } from '../src/kernel.js';
import { indexResults } from '../src/result-search.js';
import { createPageIndex } from '../src/router/index.js';
import { resultMarks, numericalMark, numericalDetailMark } from '../src/verification.js';
import { packetPrompt, researchPacket } from '../src/research-packet.js';
import { previewPacket } from '../src/packet-import.js';

const source = publicData( await readData() );
const read = ( name ) => readFileSync( new URL( '../dist/' + name, import.meta.url ), 'utf8' );
const site = JSON.parse( read( 'data/public.json' ) );
const blob = read( studyFile );
const data = JSON.parse( blob );
const rows = indexResults( site, createPageIndex( site ) );
const primary = 'N7-result-5@1';
const secondary = 'N7-result-6@1';
const row = ( id ) => rows.find( ( r ) => r.claim.id === id && r.section === 'numerical' );

test( 'Independent reruns reproduce the bundled source, numerical tables and curves', () => {
    const { evidence, body } = replayBundle( source );
    assert.equal( body, blob );
    assert.deepEqual( evidence, site.evidence.filter( isStudyRecord ) );
    assert.equal( hash( data.source ), data.sourceSha256 );
    const code = readFileSync(
        new URL( '../src/replications.js', import.meta.url ),
        'utf8',
    ).replaceAll( '\r\n', '\n' );
    assert( data.source.startsWith( code ) );
    assert.deepEqual( Object.keys( data.results ).sort(), Object.keys( studies ).sort() );
    for ( const [ id, spec ] of Object.entries( studies ) ) {
        const item = row( id );
        const proof = item.evidence.find( isStudyRecord );
        assert.equal( proof.artifactSha256, hash( blob ) );
        assert.equal( recordedStudy( proof ), spec );
        const saved = data.results[ id ].run;
        assert.equal( saved.alternate, false );
        const other = runStudy( id, true );
        assert.equal( other.alternate, true );
        assert.notDeepEqual( other.plot.points, saved.plot.points );
        assert.equal( numericalMark( item ), spec.grade );
        assert.equal( item.status === 'reproducible', spec.grade === 'run' );
        assert.deepEqual( resultMarks( item ), [ spec.grade ] );
        assert.equal( numericalDetailMark( item ), null );
        if ( spec.grade === 'run' ) assert( spec.paperSha256 );
    }
    assert.throws( () => runStudy( 'N7-result-5@2' ) );
    assert.throws( () => runStudy( 'constructor' ) );
    assert.throws( () => runStudy( primary, 'false' ) );
} );

test( 'Temporal order replay checks six cases against an independent complex Fourier grid', () => {
    const id = 'M1-result-7@1';
    const { rows: samples, plot } = data.results[ id ].run;
    assert.equal( numericalMark( row( id ) ), 'some' );
    assert.equal( samples.length, 6 );
    assert.equal( plot.points.length, 9 );
    assert.equal( plot.points[ 0 ][ 0 ], 0.05 / 2560 );
    assert.equal( plot.points.at( -1 )[ 0 ], 0.005 );
    // Independent double-precision FFT on the full 24 × 24 grid, with
    // unshifted sine data, full-period Gaussian samples and no cosine reduction.
    const expected = [
        [ 0.0001946576808813708, 1.78209884965355e-8 ],
        [ 0.00013160224523368823, 2.64131616312763e-8 ],
        [ 0.0022192875853175036, 2.03397122569251e-6 ],
        [ 0.0007175923149142218, 3.26309949867486e-7 ],
        [ 0.0009474291127530692, 4.07494986323768e-7 ],
        [ 0.00281597060514505, 2.7023110872062e-6 ],
    ];
    for ( const [ j, [ e, r, first, p, second, q, drift ] ] of samples.entries() ) {
        assert.equal( e, j < 3 ? 0.1 : 0.01 );
        assert.equal( r, 2 ** ( j % 3 ) );
        assert( Math.abs( first - expected[ j ][ 0 ] ) < 1e-11 );
        assert( Math.abs( second - expected[ j ][ 1 ] ) < 1e-11 );
        assert( p > 0.87 && p < 1 && q > 1.98 && q < 2.02 );
        assert( drift < 1e-12 );
    }
    for ( const [ dt, lo1, hi1, lo2, hi2 ] of plot.points ) {
        assert( dt > 0 && lo1 > 0 && lo2 > 0 && lo1 <= hi1 && lo2 <= hi2 );
    }
} );

test( 'Figure 1 checks every cell balance, both offsets and the three exact peaks', () => {
    const id = 'N3-figure-1@1';
    const { rows, plot } = data.results[ id ].run;
    const alt = runStudy( id, true );
    const exact = [ 21 / 512, 85 / 2048, 87381 / 2097152 ];
    assert.equal( plot.points.length, 1074 );
    assert.equal( numericalMark( row( id ) ), 'run' );
    assert.equal( row( id ).lean.kind, 'step' );
    assert.deepEqual( resultMarks( row( id ) ), [ 'run' ] );
    for ( const [ j, [ n, offset, peak, gap, residual, error ] ] of rows.entries() ) {
        assert.equal( offset, 0 );
        assert( Math.abs( peak - exact[ j ] ) < 1e-13 && gap > 1 / 48 );
        assert( residual < 1e-11 && error < 1e-13 );
        assert( alt.rows[ j ][ 1 ] > 0 && alt.rows[ j ][ 3 ] > 0 );
        let value = 0;
        for ( let i = 0; i < n; i++ ) {
            const x = ( i + 0.5 ) / n;
            const y = plot.points.find( ( p ) => p[ 0 ] === x );
            assert( y );
            if ( i ) value += ( 4 / ( 3 * n ) ) * ( i / n ) * ( 1 - i / n ) * ( 1 - ( 2 * i ) / n );
            assert( Math.abs( y[ j + 2 ] - value ) < 1e-13 );
        }
    }
} );

test( 'The manufactured solution checks both error orders and extreme eigenvalues', () => {
    const { rows } = data.results[ primary ].run;
    assert.equal( rows.length, 6 );
    for ( const [ m, error, target, gradient, reported, condition, printed ] of rows ) {
        assert.equal( Number( error.toPrecision( 3 ) ), target );
        assert.equal( Number( gradient.toPrecision( 3 ) ), reported );
        assert.equal( Number( condition.toFixed( 4 ) ), printed );
        const h = 0.4 / m;
        assert( Math.abs( gradient / h - 1 / Math.sqrt( 3 ) ) < 1e-5 );
        assert( Math.abs( error / ( h * h ) - 1 / Math.sqrt( 180 ) ) < 2e-6 );
    }
    const scaled = data.results[ secondary ].run.rows.at( -1 );
    assert( scaled[ 3 ] > 3 * scaled[ 1 ] );
    const zeros = data.results[ 'N9-result-7@1' ].run.rows.filter( ( r ) => r.at( -1 ) !== null );
    assert.equal( zeros.length, 2 );
    assert( Math.abs( zeros[ 0 ].at( -1 ) - 5.8843 ) < 0.0001 );
    assert( Math.abs( zeros[ 1 ].at( -1 ) - 6.8385 ) < 0.0001 );
    const h = data.results[ 'N15-result-7@1' ].run.rows;
    assert( h.every( ( [ s, order ] ) => Math.abs( order - ( 2 - s ) ) < 0.003 ) );
} );

test( 'Changed statements, replay forgeries and incomplete scope never grant full reproduction', () => {
    const r = row( primary );
    const e = r.evidence.find( isStudyRecord );
    for ( const change of [
        { scope: 'Unrelated' },
        { id: 'other' },
        { widget: undefined },
        { claimId: secondary },
        { url: 'https://example.org/data' },
        { command: '' },
        { status: 'failed' },
    ] ) {
        const changed = { ...e, ...change };
        assert.equal( recordedStudy( changed ), null );
        assert.equal( numericalMark( { ...r, evidence: [ changed ] } ), null );
        assert.throws( () => validate( { ...source, evidence: [ ...source.evidence, changed ] } ) );
    }
    const changed = structuredClone( source );
    changed.claims
        .find( ( c ) => c.id === primary )
        .assumptions.push( 'Additional boundary requirement.' );
    assert.throws( () => replayBundle( changed ), /Different numerical statement/ );
    assert.throws( () => replayBundle( site ), /pre-existing/ );
    const later = { ...r, claim: { ...r.claim, id: 'N7-result-5@2', version: 2 } };
    assert.equal( numericalMark( later ), null );
    assert.equal( numericalMark( { ...r, evidence: [ e, e ] } ), null );
    assert.equal( numericalMark( { ...r, section: 'theory' } ), null );
} );

test( 'The interior run is independently pinned to verified JSON and one result version', async ( t ) => {
    let payload = read( 'data/experiment.json' );
    const nativeFetch = globalThis.fetch;
    t.mock.method( globalThis, 'fetch', async ( url ) => {
        assert.equal( url, interiorUrl );
        return new Response( payload );
    } );
    assert.equal( await checkInterior( site, matchesDigest ), true );
    const checked = archiveHref( interiorUrl );
    assert.match( checked, /^blob:/ );
    const original = payload;
    payload = '{"stale":true}';
    assert.equal( await checkInterior( site, matchesDigest ), false );
    assert.equal( await ( await nativeFetch( checked ) ).text(), original );
    payload = original;
    const e = site.evidence.find( ( r ) => r.claimId === interiorId && r.kind === 'numerical' );
    assert.equal( await checkInterior( { ...site, evidence: [ e, e ] }, matchesDigest ), false );
    assert.equal(
        await checkInterior(
            { ...site, evidence: [ { ...e, claimId: 'N3-interior-demo@2' } ] },
            matchesDigest,
        ),
        false,
    );
    assert.equal(
        await checkInterior(
            { ...site, evidence: [ { ...e, artifactSha256: 'a'.repeat( 64 ) } ] },
            matchesDigest,
        ),
        false,
    );
} );

test( 'Browser rejects stale numerical bytes, changed source and duplicate receipts', async ( t ) => {
    let response = blob;
    t.mock.method( globalThis, 'fetch', async ( url ) => {
        assert.equal( url, studyUrl );
        return new Response( response );
    } );
    const loaded = await readStudies( site, matchesDigest );
    assert.equal( loaded.digest, hash( blob ) );
    response = blob + ' ';
    await assert.rejects( readStudies( site, matchesDigest ), /record mismatch/ );
    const revise = ( replacement ) => {
        response = JSON.stringify( replacement );
        return {
            ...site,
            evidence: site.evidence.map( ( e ) =>
                isStudyRecord( e ) ? { ...e, artifactSha256: hash( response ) } : e,
            ),
        };
    };
    await assert.rejects(
        readStudies( revise( { ...data, source: data.source + '\n' } ), matchesDigest ),
        /bundle mismatch/,
    );
    const figureId = 'N3-figure-1@1';
    const changed = structuredClone( data );
    const check = changed.results[ figureId ];
    assert.equal( hash( check.figureCheck ), check.figureCheckSha256 );
    assert.equal(
        check.figureCheck,
        readFileSync( new URL( '../scripts/check-figure.py', import.meta.url ), 'utf8' ).replaceAll(
            '\r\n',
            '\n',
        ),
    );
    check.figureCheck += ' ';
    await assert.rejects( readStudies( revise( changed ), matchesDigest ), /result mismatch/ );
    const clone = structuredClone( data );
    clone.results[ secondary ].grade = 'run';
    await assert.rejects( readStudies( revise( clone ), matchesDigest ), /result mismatch/ );
    response = blob;
    await assert.rejects(
        readStudies(
            { ...site, evidence: [ ...site.evidence, site.evidence.find( isStudyRecord ) ] },
            matchesDigest,
        ),
        /bundle mismatch/,
    );
} );

test( 'A separate failed check withdraws the badge while retaining the recorded replay', async ( t ) => {
    const id = 'N3-figure-1@1';
    const failure = { id: 'independent-failure', claimId: id, kind: 'numerical', status: 'failed' };
    const conflict = { ...site, evidence: [ ...site.evidence, failure ] };
    t.mock.method( globalThis, 'fetch', async () => new Response( blob ) );
    const loaded = await readStudies( conflict, matchesDigest );
    assert.deepEqual( loaded.results[ id ].run, data.results[ id ].run );
    const checked = indexResults( conflict, createPageIndex( conflict ) );
    const item = checked.find( ( r ) => r.section === 'numerical' && r.claim.id === id );
    assert.equal( item.status, 'concern' );
    assert.equal( numericalMark( item ), null );
    assert.deepEqual( resultMarks( item ), [] );
    assert.equal( numericalMark( checked.find( ( r ) => r.claim.id === interiorId ) ), 'run' );
} );

test( 'The numerical brief separates mathematical references from reproduction', () => {
    const id = 'N3-figure-1@1';
    const packet = researchPacket( [ row( id ) ], 'https://example.org/NonlocalAtlasDemo/' );
    const text = packetPrompt( packet );
    assert.deepEqual( packet.results[ 0 ].lean, row( id ).lean );
    assert.match(
        text,
        /Related mathematics in Lean\. Only numerical run records establish reproduction\./,
    );
    assert.doesNotMatch( text, /- Lean · Proof step/ );
    assert( text.includes( row( id ).lean.declarations[ 0 ].name ) );
    assert( text.includes( 'replications.json' ) );
    const mixed = row( 'N9-result-7@1' );
    const brief = packetPrompt( researchPacket( [ mixed ], 'https://example.org/NonlocalAtlasDemo/' ) );
    const model = mixed.lean.declarations.find( ( d ) => d.kind === 'model' );
    assert( brief.includes( 'Related model · ' + model.name ) );
} );

test( 'Numerical sources travel with the selected version in an exported packet', () => {
    const origin = 'https://example.org/NonlocalAtlasDemo/';
    const packet = researchPacket( [ row( primary ), row( secondary ) ], origin );
    for ( const result of packet.results ) {
        const e = result.evidence.find( ( e ) => e.widget === 'numerical-replay' );
        assert.equal( e.claimId, result.claim.id );
        assert.equal( e.url, new URL( studyUrl, origin ).href );
    }
    assert.deepEqual( previewPacket( packet, rows, [], origin ).changes, [] );
    packet.results[ 0 ].evidence.find( ( e ) => e.widget === 'numerical-replay' ).artifactSha256 =
        '0'.repeat( 64 );
    assert.equal( previewPacket( packet, rows, [], origin ).changes.length, 1 );
} );

test( 'N12 Figure 4 stays with its own manuscript and cannot borrow the other digest', () => {
    const id = 'N12-result-5@1';
    const claim = source.claims.find( ( c ) => c.id === id );
    const editions = JSON.parse(
        readFileSync( new URL( '../kernel/editions.json', import.meta.url ), 'utf8' ),
    );
    const entry = editions.N12;
    const edition = numericalEdition( editions, claim );
    assert.notEqual( edition, entry );
    assert.equal( edition.sourceVersion, 'Accepted manuscript, 12 July 2016' );
    assert.equal( edition.sha256, null );
    assert.equal( data.results[ id ].grade, 'some' );
    assert.equal( data.results[ id ].paperSha256, null );
    assert.equal( data.results[ id ].url, edition.sourceUrl );
    assert.equal( data.results[ id ].edition, edition.sourceVersion );
    const switched = {
        ...claim,
        sourceVersion: entry.sourceVersion,
        sourceUrl: entry.sourceUrl,
    };
    assert.throws( () => numericalEdition( editions, switched ), /missing numerical edition/ );
    entry.supportingEditions.push( { ...edition } );
    assert.throws( () => numericalEdition( editions, claim ), /Ambiguous/ );
} );

test( 'The N12 plot has stable precision while the minimizing rows keep their full precision', () => {
    const id = 'N12-result-5@1';
    for ( const alternate of [ false, true ] ) {
        const { rows, plot } = runStudy( id, alternate );
        assert.equal( plot.points.length, alternate ? 3200 : 800 );
        for ( const [ ratio, ...samples ] of plot.points ) {
            assert.equal( samples.length, 4 );
            assert( ratio > 1 / Math.sqrt( 2 ) && ratio <= 1.5 );
            for ( const y of samples ) assert.equal( y, Number( y.toPrecision( 12 ) ) );
        }
        for ( const [ exponent, ratio, maximum, ...residuals ] of rows ) {
            const column = exponent + 1;
            assert.equal( maximum, Math.max( ...residuals.map( Math.abs ) ) );
            const point = plot.points.find( ( p ) => p[ 0 ] === ratio );
            const shown = Number( maximum.toPrecision( 12 ) );
            assert.equal( point[ column ], shown );
            assert.equal( Math.min( ...plot.points.map( ( p ) => p[ column ] ) ), shown );
        }
        assert( rows.some( ( r ) => r[ 2 ] !== Number( r[ 2 ].toPrecision( 12 ) ) ) );
    }
} );
