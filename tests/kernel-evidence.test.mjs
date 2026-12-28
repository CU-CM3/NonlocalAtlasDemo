import assert from 'node:assert/strict';
import test from 'node:test';
import { readFileSync } from 'node:fs';
import {
    canonicalDeclaration,
    claimQuery,
    exactFirst,
    declarationKind,
    scopeDescription,
    matchesDigest,
    paperProof,
    followsDependencies,
    indexCatalog,
    kernelHref,
    proofRecord,
    resultDeclaration,
    validIndex,
    visibleExcerpt,
} from '../src/kernel.js';
import { itemInspector, mapResultIndex } from '../src/item-inspector.js';
import { createPageIndex, paperHref } from '../src/router/index.js';
import { indexResults, findResults, resultHref, exportResults } from '../src/result-search.js';
import { readSearchLocation, searchHref } from '../src/search-location.js';
import { leanMark } from '../src/verification.js';
import { packetPrompt, researchPacket } from '../src/research-packet.js';
import { previewPacket } from '../src/packet-import.js';
test( 'The research inspector and the paper share versioned rows and confidence', () => {
    const { items } = createPageIndex( atlas );
    const results = mapResultIndex( atlas );
    const papers = new Map( atlas.papers.map( ( p ) => [ p.id, p ] ) );
    const inspect = ( selected ) =>
        itemInspector( { data: atlas, items, papers, selected, results, tab: 'evidence' } );
    const h5 = inspect( 'H5' );
    assert.equal( h5.rows.length, atlas.claims.filter( ( c ) => c.paperId === 'H5' ).length );
    // A formerly model-only claim can acquire a paper-specific proof step.
    // Select the model fixture from individual declaration scopes, not the inspector.
    const model = atlas.claims.find(
        ( c ) =>
            c.section === 'theory' &&
            kernel.byClaim[ c.id ].names.every(
                ( name ) => catalog.declarations.get( name ).scope === 'model',
            ),
    );
    assert( model );
    for ( const [ key, kind ] of [
        [ 'F7-result-3@1', 'full' ],
        [ 'H5-t3-2@1', 'step' ],
        [ 'H5-t4-1@1', 'step' ],
        [ model.id, 'model' ],
    ] ) {
        const inspector = inspect( key );
        assert.equal( inspector.rows.length, 1 );
        assert.equal( inspector.rows[ 0 ].claim.id, key );
        assert.equal( inspector.rows[ 0 ].lean.kind, kind );
        assert.doesNotMatch( inspector.content, /No evidence recorded/ );
        assert.doesNotMatch( inspector.heading, /Unreviewed/ );
    }
} );

test( 'A new step or complete proof retains the scope of its earlier model', () => {
    for ( const [ id, proof, scope, model ] of [
        [ 'H5-t4-1@1', 'H5Path.theorem41', 'step', 'H5.augmented_composition' ],
        [ 'A7-t2-2@1', 'A7.Fifth.fractional_limit', 'full', 'A7Profiles.fractional' ],
    ] ) {
        const entry = kernel.byClaim[ id ];
        const prefix = 'NonLocalLib.Application.';
        assert.equal( entry.kind, scope );
        for ( const [ label, expected ] of [
            [ proof, scope ],
            [ model, 'model' ],
        ] ) {
            const name = prefix + label;
            assert( entry.names.includes( name ) );
            const d = catalog.declarations.get( name );
            assert.equal( d.claim, id );
            assert.equal( d.scope, expected );
            assert( visibleExcerpt( catalog, d ).source.includes( label.split( '.' ).at( -1 ) ) );
        }
        const passed = atlas.evidence.filter(
            ( e ) => e.claimId === id && e.kind === 'formal' && e.status === 'passed',
        );
        assert.equal( passed.length, scope === 'full' ? 1 : 0 );
    }
} );

const read = ( path ) => JSON.parse( readFileSync( new URL( '../dist/data/' + path, import.meta.url ) ) );
const atlas = read( 'public.json' );
const kernel = atlas.kernel;
const catalog = indexCatalog( kernel, read( 'kernel.json' ) );
const base = 'https://example.org/atlas/';
const id = 'S02-lemma-1@1';
const second = 'NonLocalLib.Application.S02.uniformSpectralError';

test( 'Inline code starts on the real declaration line and keeps the original proof bytes', () => {
    for ( const d of catalog.declarations.values() ) {
        if ( !d.claim ) continue;
        const shown = visibleExcerpt( catalog, d );
        const whole = visibleExcerpt( catalog, d, true );
        assert.equal( whole.first, 1 );
        assert.equal(
            shown.source,
            whole.source
                .split( '\n' )
                .slice( shown.first - 1, d.end )
                .join( '\n' ),
        );
        assert.match( shown.source, /(?:theorem|lemma)\s/ );
        assert( !shown.source.startsWith( '/--' ), d.name );
        assert( shown.first >= d.start && shown.first <= d.end );
    }
} );

test( 'A full proof has a matching evidence record for one checked source and edition', () => {
    const proofs = atlas.evidence.filter( ( e ) => e.kind === 'formal' && e.status === 'passed' );
    assert.equal( proofs.length, kernel.scopes.full );
    for ( const item of proofs ) {
        const b = kernel.byClaim[ item.claimId ];
        assert.equal( b.kind, 'full' );
        assert.equal( b.primary, b.names[ 0 ] );
        assert.deepEqual(
            b.names.filter( ( name ) => catalog.declarations.get( name ).scope === 'full' ),
            [ b.primary ],
        );
        const d = catalog.declarations.get( b.primary );
        assert.equal( item.artifactSha256, catalog.modules.get( d.module ).sha256 );
        assert.deepEqual( item.axioms, d.axioms );
        assert( item.summary.includes( d.name ) );
        assert( item.url.endsWith( d.module.split( '.' ).at( -1 ) + '.lean#L' + d.start + '-L' + d.end ) );
        assert( !validIndex( { ...atlas, evidence: atlas.evidence.filter( ( e ) => e !== item ) } ) );
    }
    const original = proofs.find( ( e ) => e.claimId === 'F7-result-3@1' );
    assert( original );
    const rest = atlas.evidence.filter( ( e ) => e !== original );
    assert(
        !validIndex( {
            ...atlas,
            evidence: [
                ...atlas.evidence,
                { ...original, id: 'other-proof', claimId: 'F7-result-4@1' },
            ],
        } ),
    );
    for ( const fields of [
        { id: 'external-record-7' },
        { fidelity: 'pending' },
        { noSorry: false },
        { claimId: 'F7-result-3@2' },
        { axioms: [ 'sorryAx' ] },
        { summary: 'checked' },
        { artifactSha256: '-' },
    ] )
        assert( !validIndex( { ...atlas, evidence: [ ...rest, { ...original, ...fields } ] } ) );
} );

test( 'The primary theorem and the other steps retain different scopes in every export', () => {
    const key = 'N3-t3-3@1';
    const b = kernel.byClaim[ key ];
    assert.equal( b.primary, 'NonLocalLib.Application.N3.intervalInverse' );
    const secondary = 'NonLocalLib.Application.N3.inverseBound';
    assert( b.names.includes( secondary ) );
    assert.equal( declarationKind( b, secondary ), 'step' );
    assert.equal( declarationKind( b, '' ), 'full' );
    const claim = atlas.claims.find( ( c ) => c.id === key );
    assert.match( scopeDescription( claim, b, secondary ), /Supporting step/ );
    const record = proofRecord( kernel, key );
    assert.equal( record.primary, b.primary );
    for ( const d of record.declarations )
        assert.equal( d.kind, d.name === b.primary ? 'full' : 'step' );
    for ( const tamper of [
        ( row ) => delete row.primary,
        ( row ) => ( row.primary = secondary ),
        ( row ) => row.names.reverse(),
        ( row ) => {
            row.primary = secondary;
            row.names.reverse();
        },
    ] ) {
        const k = structuredClone( kernel );
        tamper( k.byClaim[ key ] );
        assert( !validIndex( { ...atlas, kernel: k } ) );
    }
    const catalogCopy = read( 'kernel.json' );
    catalogCopy.declarations.find( ( d ) => d.name === secondary ).scope = 'full';
    assert.throws( () => indexCatalog( kernel, catalogCopy ), /scope mismatch/ );
    const revised = atlas.claims.find( ( c ) => c.id === 'C2-P7.2@2' );
    assert.match( scopeDescription( revised, kernel.byClaim[ revised.id ], '' ), /Atlas revision/ );
    assert.match(
        atlas.evidence.find( ( e ) => e.claimId === revised.id && e.kind === 'formal' ).summary,
        /Atlas revision/,
    );
} );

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

test( 'Public data, displayed scope and source catalog must match the release', async () => {
    const bytes = readFileSync( new URL( '../dist/data/public.json', import.meta.url ) );
    const html = readFileSync( new URL( '../dist/index.html', import.meta.url ), 'utf8' );
    const stamp = html.match( /name="atlas-sha256" content="([0-9a-f]{64})"/ )[ 1 ];
    assert( await matchesDigest( bytes, stamp ) );
    const mixed = structuredClone( atlas );
    const a = mixed.kernel.byClaim[ 'N3-interior-demo@1' ];
    const full = mixed.kernel.byClaim[ 'C2-T3.1@1' ];
    assert.equal( full.kind, 'full' );
    [ a.kind, full.kind ] = [ full.kind, a.kind ];
    // The primary declaration and checked statement must agree with the full scope.
    assert( !validIndex( mixed ) );
    [ a.kind, full.kind ] = [ full.kind, a.kind ];
    assert( validIndex( mixed ) );
    // Mixed records carry an explicit list of steps. An experiment cannot inherit it.
    const entries = Object.values( mixed.kernel.byClaim );
    const combined = entries.find( ( entry ) => entry.kind === 'step' && entry.steps );
    assert( combined?.steps.length && combined.steps.length < combined.names.length );
    [ a.kind, combined.kind ] = [ combined.kind, a.kind ];
    assert( !validIndex( mixed ) );
    [ a.kind, combined.kind ] = [ combined.kind, a.kind ];
    assert( validIndex( mixed ) );
    // A pure step has no such marker. The digest and catalog must still catch the swap.
    const b = entries.find( ( entry ) => entry.kind === 'step' && !Object.hasOwn( entry, 'steps' ) );
    assert.equal( a.kind, 'experiment' );
    assert.equal( b.kind, 'step' );
    [ a.kind, b.kind ] = [ b.kind, a.kind ];
    // Counts and IDs alone cannot detect a swap between two non-full records.
    assert( validIndex( mixed ) );
    const changed = Buffer.from( JSON.stringify( mixed, null, 2 ) + '\n' );
    assert( !( await matchesDigest( changed, stamp ) ) );
    assert.throws( () => indexCatalog( mixed.kernel, read( 'kernel.json' ) ), /scope mismatch/ );
} );

test( 'A precise Lean name wins over case-insensitive and prefix matches', () => {
    const rows = [ ...catalog.declarations.values() ].map( ( d ) => ( { id: d.name } ) );
    for ( const name of [
        'NonLocalLib.Kernel.Regional.margin',
        'NonLocalLib.Kernel.Neumann.bounds',
        'NonLocalLib.Kernel.FourierWeight.absolute',
    ] ) {
        const found = rows.filter( ( row ) => row.id.toLowerCase().includes( name.toLowerCase() ) );
        assert( found.length > 1 );
        const ranked = exactFirst( found, ' ' + name + ' ' );
        assert.equal( ranked[ 0 ].id, name );
        assert.deepEqual( new Set( ranked ), new Set( found ) );
    }
} );

test( 'Search, matrix and paper use a single declaration from this version', () => {
    const row = indexResults( atlas, createPageIndex( atlas ) ).find(
        ( entry ) => entry.claim.id === 'H5-t3-2@1',
    );
    const found = resultDeclaration( row, 'age_preserves_one_iff' );
    assert.equal( found, 'NonLocalLib.Application.H5RoundTwo.age_preserves_one_iff' );
    assert.equal( resultDeclaration( row, 'age_' ), '' );
    assert.equal( resultDeclaration( row, 'H5' ), '' );
    assert.equal( resultHref( row, found ), paperHref( 'H5', row.claim.id, 'theory', found ) );
    assert.equal(
        resultHref( row, 'NonLocalLib.Application.S02.uniformSpectralError' ),
        resultHref( row ),
    );
} );

test( 'The paper address can preserve the active declaration and section', () => {
    const url = paperHref( 'S02', id, 'theory', second );
    const page = createPageIndex( atlas ).resolve( url );
    assert.equal( page.claimId, id );
    assert.equal( page.claimSection, 'theory' );
    assert.equal( new URLSearchParams( url.split( '?' )[ 1 ] ).get( 'proof' ), second );
    const params = new URLSearchParams( url.split( '?' )[ 1 ] );
    assert.equal( paperProof( params, 'theory' ), second );
    assert.equal( paperProof( params, 'numerical' ), null );
    params.append( 'proof', 'NonLocalLib.Application.N5.noUniformBound' );
    assert.equal( paperProof( params, 'theory' ), null );
    params.set( 'proof', second );
    params.append( 'section', 'theory' );
    assert.equal( paperProof( params, 'theory' ), null );
    assert.equal( paperHref( 'S02', id ), '#paper/S02/S02-lemma-1%401' );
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
    const root = 'NonLocalLib.Application.N3.meanCompact';
    const child = 'NonLocalLib.Application.N3.meanPoincare';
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
    const linked = rows.filter( ( row ) => row.section === 'theory' && row.lean?.kind );
    assert.deepEqual(
        found.map( ( row ) => row.claim.id ),
        linked.map( ( row ) => row.claim.id ),
    );
    assert.deepEqual( findResults( rows, { ...filters, section: 'numerical' } ), [] );
    for ( const row of rows.filter( ( r ) => r.section === 'numerical' ) ) {
        assert( !row.text.some( ( field ) => field.name === 'Lean' ) );
        const name = row.lean?.declarations[ 0 ]?.name;
        if ( name ) {
            assert.equal( resultDeclaration( row, name ), '' );
            assert.equal( catalog.declarations.get( name ).claim, row.claim.id );
        }
    }
    assert( found.some( ( row ) => row.status !== 'lean' ) );
    assert( readSearchLocation( searchHref( 'results', filters ) ).filters.leanOnly );
    assert( !readSearchLocation( '#papers?withLean=1' ).filters.leanOnly );
    // The result comparison is versioned. A link to the older statement
    // must not silently select the revision with a new proof.
    const retired = index.resolve( '#compare/theory/S02-lemma-1%401/theory/E8-t2-6%401' );
    assert( !retired.results );
    assert( !kernel.byClaim[ 'E8-t2-6@1' ] );
    const pair = index.resolve( '#compare/theory/S02-lemma-1%401/theory/E8-t2-6%402' ).results;
    assert.equal( pair.length, 2 );
    assert.equal( pair[ 1 ].claim.id, 'E8-t2-6@2' );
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
    // An additional, as-yet unformalized version must never inherit its predecessor's code.
    const next = { ...query[ 0 ].claim, id: 'S02-lemma-1@999', version: 999 };
    const draft = { ...atlas, claims: [ ...atlas.claims, next ] };
    const draftRows = indexResults( draft, createPageIndex( draft ) );
    const unmatched = draftRows.find( ( row ) => row.claim.id === next.id );
    assert.deepEqual( unmatched.lean, proofRecord( kernel, next.id ) );
    assert.equal( unmatched.lean.label, 'No Lean verification' );
    assert.deepEqual( unmatched.lean.declarations, [] );
    assert( !findResults( draftRows, filters ).includes( unmatched ) );
} );

test( 'Earlier declaration links resolve only to their exact new names', () => {
    const old = 'Applications.S02.uniformSpectralError';
    assert.equal( canonicalDeclaration( old ), second );
    assert.equal( canonicalDeclaration( second ), second );
    assert.equal(
        canonicalDeclaration( 'NonlocalKernel.Profile.norm' ),
        'NonLocalLib.Kernel.Profile.norm',
    );
    assert.equal( canonicalDeclaration( 'xApplications.S02.example' ), 'xApplications.S02.example' );
    const p = new URLSearchParams( { section: 'theory', proof: old } );
    assert.equal( paperProof( p, 'theory' ), second );
    p.append( 'proof', second );
    assert.equal( paperProof( p, 'theory' ), null );
    const link = '#results?view=matrix&focus=first&proof=' + old;
    assert.equal( readSearchLocation( link ).matrix.proof, second );
    assert.equal( readSearchLocation( link + '&proof=' + old ).matrix.proof, '-' );
} );

test( 'An old paper bookmark with no section cannot acquire a newer proof', () => {
    const index = createPageIndex( atlas );
    const expired = index.resolve( '#paper/P6/P6-result-6%401' );
    assert.equal( expired.invalidTarget, true );
    assert.equal( expired.claimId, undefined );
    assert.deepEqual( expired.alternative, { id: 'P6-result-6@2', section: 'theory' } );
    for ( const link of [
        '#paper/P6/S02-lemma-1%401',
        '#paper/P6/P6-result-6%4099',
        '#paper/P6/P6-result-6%402/extra',
    ] ) {
        const unknown = index.resolve( link );
        assert.equal( unknown.invalidTarget, true );
        assert.equal( unknown.claimId, undefined );
        assert.equal( unknown.alternative, undefined );
    }
    const current = index.resolve( '#paper/P6/P6-result-6%402' );
    assert.equal( current.claimId, 'P6-result-6@2' );
    assert( !current.invalidTarget );
    assert( !index.resolve( '#paper/P6' ).invalidTarget );
} );

test( 'Revised results keep their scope when readers select an auxiliary declaration', () => {
    let checked = 0;
    for ( const claim of atlas.claims ) {
        const entry = kernel.byClaim[ claim.id ];
        if ( claim.extractionStatus !== 'repaired_statement' || entry?.kind !== 'full' ) continue;
        for ( const name of entry.names ) {
            const note = scopeDescription( claim, entry, name );
            assert.match( note, /Atlas revision/ );
            if ( name !== entry.primary ) {
                assert.match( note, /Supporting step|related model/i );
                checked++;
            }
        }
    }
    assert( checked > 0 );
} );

test( 'Reviewed examples listed alongside a full proof stay models', () => {
    const id = 'sample@2';
    const receipt = 'a'.repeat( 64 );
    const record = {
        claimId: id,
        receipt,
        kind: 'full',
        primary: 'main',
        models: [ 'example' ],
        declarations: [
            { name: 'main', kind: 'full' },
            { name: 'step', kind: 'step' },
            { name: 'example', kind: 'model' },
        ],
    };
    assert.equal( leanMark( record, id ), 'full' );
    assert.equal( leanMark( record, 'sample@1' ), null );
    for ( const models of [ [], null, [ 'main' ], [ 'other' ], [ 'step' ], [ 'example', 'example' ] ] )
        assert.equal( leanMark( { ...record, models }, id ), null );
    for ( const declarations of [
        [ null ],
        [ undefined ],
        [ 'main' ],
        [ { name: '   ' } ],
        [ { name: 42 } ],
        { length: 1 },
        null,
        [],
    ] ) {
        for ( const kind of [ 'full', 'model', 'step' ] ) {
            assert.equal( leanMark( { ...record, kind, declarations }, id ), null );
            assert.equal( leanMark( { claimId: id, receipt, kind, declarations }, id ), null );
        }
    }
    const unlisted = structuredClone( record );
    delete unlisted.models;
    assert.equal( leanMark( unlisted, id ), null );
    const wrong = structuredClone( record );
    wrong.declarations[ 2 ].kind = 'step';
    assert.equal( leanMark( wrong, id ), null );
} );

test( 'Completing a revised proof does not promote an earlier related model', () => {
    const key = 'S05-result-2@2';
    const proof = kernel.byClaim[ key ];
    const main = 'NonLocalLib.Application.S05.Reconstruction.dirichlet';
    const other = 'NonLocalLib.Application.S05.stability';
    assert.equal( proof.kind, 'full' );
    assert.equal( proof.primary, main );
    assert.deepEqual( proof.models, [ other ] );
    assert.equal( declarationKind( proof, main ), 'full' );
    assert.equal( declarationKind( proof, other ), 'model' );
    const claim = atlas.claims.find( ( item ) => item.id === key );
    assert.match( scopeDescription( claim, proof, main ), /Atlas revision/ );
    assert.match( scopeDescription( claim, proof, other ), /related model/i );
    const record = proofRecord( kernel, key );
    assert.deepEqual( record.models, [ other ] );
    assert.equal( leanMark( record, key ), 'full' );
    assert.match( scopeDescription( claim, proof, other ), /Atlas revision/ );
    assert.equal( record.declarations.find( ( d ) => d.name === other ).kind, 'model' );
    for ( const change of [
        ( row ) => ( row.models = [] ),
        ( row ) => ( row.models = [ main ] ),
        ( row ) => ( row.models = [ other, other ] ),
        ( row ) => ( row.models = [ 'NonLocalLib.Application.Unknown' ] ),
    ] ) {
        const k = structuredClone( kernel );
        change( k.byClaim[ key ] );
        assert( !validIndex( { ...atlas, kernel: k } ) );
    }
    const altered = read( 'kernel.json' );
    altered.declarations.find( ( d ) => d.name === other ).scope = 'step';
    assert.throws( () => indexCatalog( kernel, altered ), /scope mismatch/ );
} );
