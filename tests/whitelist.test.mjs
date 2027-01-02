import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import test from 'node:test';
import { affectedResults, publicData, readData, reviewData, validate } from '../scripts/model.mjs';
import { readCatalog } from '../scripts/catalog.mjs';
import { makeZip, packageFiles } from '../scripts/kernel.mjs';
import { contributions, resultDescription } from '../src/contributions.js';
import { createPageIndex } from '../src/router/index.js';
import { indexResults } from '../src/result-search.js';
import { textMentions } from '../src/galaxy/mentions.js';
import {
    libraryCoverage,
    libraryScope,
    leanMark,
    markDescription,
    markCounts,
    numericalMark,
    numericalDetailMark,
    resultMarks,
} from '../src/verification.js';
import { interiorRunScope } from '../src/experiment.js';
import { matrixHref, readSearchLocation, searchHref } from '../src/search-location.js';

const raw = await readData();
const archived = reviewData( raw );
const view = publicData( raw );
const file = ( name ) => readFileSync( new URL( '../dist/data/' + name, import.meta.url ) );
const site = JSON.parse( file( 'public.json' ) );
const rows = indexResults( site, createPageIndex( site ) );

test( 'Older reading notes preserve their scope without contradicting later checks', () => {
    const id = 'review-C2-T3.1@1';
    const old = archived.reviews.find( ( r ) => r.id === id );
    const live = site.reviews.find( ( r ) => r.id === id );
    assert.match( old.notes, /still awaits/ );
    assert.doesNotMatch( live.notes, /still awaits/ );
    assert.equal( old.result, live.result );
    assert.doesNotMatch(
        site.evidence.find( ( e ) => e.id === 'evidence-N3-interior' ).scope,
        /remain unverified/,
    );
} );

test( 'A declaration round-trips with a filtered matrix bookmark, independently of the short code', () => {
    const row = rows.find( ( r ) => r.claim.id === 'N3-t3-3@1' && r.section === 'theory' );
    const name = 'NonLocalLib.Application.N3.inverseBound';
    const url = matrixHref( row, { query: 'inverse', section: 'theory', leanOnly: true }, name );
    const { filters, matrix } = readSearchLocation( url );
    assert.deepEqual( matrix, { focus: 'theory/N3-t3-3@1', proof: name } );
    assert.equal( searchHref( 'results', filters, matrix ), url );
    assert.notEqual( readSearchLocation( url + '&proof=' + name ).matrix.proof, name );
    assert.deepEqual( readSearchLocation( matrixHref( row ) ).matrix, { focus: matrix.focus } );
} );

test( 'The release omits withheld versions, stale references, old links and downloadable proofs', async () => {
    assert.equal( archived.claims.find( ( c ) => c.id === 'N5-T2.1@1' ).verdict, 'refuted' );
    for ( const id of [
        'E8-t8-2@1',
        'P12-t2@1',
        'P12-t6@1',
        'P20-t1@1',
        'C2-P7.1@1',
        'C2-P7.2@1',
        'H8-t2-1@1',
        'H8-t5-3@1',
        'N3-l3-8@1',
        'N2-theorem-2-5@1',
        'N2-theorem-2-7@1',
        'N2-theorem-2-9@1',
        'N2-theorem-3-12@1',
        'N2-theorem-4-5@1',
        'N2-lemma-3-3@1',
        'N2-theorem-3-8@1',
        'N2-theorem-3-13@1',
        'S15-result-2@1',
        'S15-result-4@1',
        'S15-result-5@1',
        'S15-result-6@1',
        'S15-result-1@1',
        'N9-result-1@1',
        'C2-P5.6@1',
        'C2-C5.4@1',
        'C2-C5.5@1',
        'C2-L5.2@1',
        'S12-L4.7@1',
        'S12-L4.9@1',
        'S12-L5.4@1',
        'S12-L5.5@1',
        'S02-theorem-4@1',
        'C9-t1-4@1',
        'M5-t3-1@1',
        'S12-T4.1@1',
        'S12-T5.1@1',
        'S12-T4.8@1',
        'S12-T4.10@1',
        'S12-T5.6@1',
        'F10-t3-9@1',
        'C9-t3-3@1',
        'N19-t2-9@1',
        'L12-t3-1@1',
        'L1-result-1@1',
        'C9-t1-10@1',
        'C13-t2-2@1',
    ] ) {
        assert( archived.claims.some( ( c ) => c.id === id ) );
        assert( !view.claims.some( ( c ) => c.id === id ) );
    }
    assert( archived.papers.find( ( p ) => p.id === 'E8' ).theoremIndex.includes( 'Theorem 8.2' ) );
    const discovery = await readCatalog( view );
    const excluded = archived.papers.find( ( p ) => p.id === 'N5' );
    assert( view.scope.excludedDois.includes( excluded.doi ) );
    assert( !discovery.papers.some( ( p ) => p.doi === excluded.doi ) );
    assert.deepEqual( discovery, JSON.parse( file( 'discovery.json' ) ) );
    assert.deepEqual( site.claims, view.claims );
    assert.deepEqual( site.edges, view.edges );
    assert( !site.claims.some( ( c ) => c.verdict === 'refuted' ) );
    assert( !site.papers.find( ( p ) => p.id === 'E8' ).theoremIndex.includes( 'Theorem 8.2' ) );
    for ( const id of [ 'S08', 'S09', 'S10', 'S12', 'E8' ] )
        assert( site.papers.some( ( p ) => p.id === id ) );
    assert( !site.claims.some( ( c ) => c.id === 'P12-t3@1' ) );
    assert( !Object.hasOwn( site.kernel.byClaim, 'P12-t3@1' ) );
    for ( const id of [ 'E8-t8-1@1', 'P12-t3@2', 'P20-t3@1' ] )
        assert( site.claims.some( ( c ) => c.id === id ) );
    const excludedText =
        /\bN5\b|(?:Applications|Application)[./]N5[A-Z]|E8-t8-2@1|P12-t[26]@1|P20-t1@1|C2-P7\.[12]@1|H8-t(?:2-1|5-3)@1|N3-l3-8@1|N2-theorem-(?:2-[579]|3-(?:8|12|13)|4-5)@1|N2-lemma-3-3@1|S15-result-[12456]@1|N9-result-1@1|C2-(?:P5\.6|C5\.[45]|L5\.2)@1|S12-L(?:4\.[79]|5\.[45])@1|S02-theorem-4@1|C9-t1-4@1|S12-T(?:4\.(?:1|8|10)|5\.[16])@1|M5-t3-1@1|F10-t3-9@1|C9-t3-3@1|N19-t2-9@1|L12-t3-1@1|L1-result-1@1|C9-t1-10@1|C13-t2-2@1/;
    for ( const name of [ 'public.json', 'kernel.json' ] )
        assert.doesNotMatch( file( name ).toString( 'utf8' ), excludedText );

    // A binary central-directory offset can contain the bytes 0x4e 0x35.
    // Verify every byte of the archive and check all UTF-8 paths and bodies
    // independently so a match at the start or end of a file is caught too.
    const release = JSON.parse( readFileSync( new URL( '../kernel/release.json', import.meta.url ) ) );
    const entries = packageFiles( release );
    assert( makeZip( entries ).equals( file( 'NonLocalLib.zip' ) ), 'Unexpected ZIP bytes' );
    for ( const [ name, content ] of entries ) {
        assert.doesNotMatch( name, excludedText );
        assert.doesNotMatch( content, excludedText, name );
    }
    assert.match( 'Applications/N5New.lean', excludedText );
    assert.match( 'NonLocalLib/Application/N5New.lean', excludedText );
    assert.match( '-- claim: H8-t5-3@1', excludedText );
    assert( !Object.hasOwn( site.leanModules, 'N5' ) );
    assert( !Object.hasOwn( site.kernel.byClaim, 'N5-T2.1@1' ) );
} );

test( 'When the paper statement is proved separately, the earlier revision keeps its own record', () => {
    const index = createPageIndex( site );
    const previous = readFileSync( new URL( '../EARLIER_PROOFS.md', import.meta.url ), 'utf8' );
    const keys = [
        'E5-t2-4',
        'E5-t2-5',
        'E5-t5-1',
        'E5-t5-4',
        'E6-t6-1',
        'E6-t6-2',
        'E6-t8-2',
        'E6-t9-3',
        'E6-t9-4',
    ];
    for ( const k of keys ) {
        const current = k + '@1';
        const earlier = k + '@2';
        const paper = k.split( '-' )[ 0 ];
        const route = ( id ) => '#paper/' + paper + '/' + encodeURIComponent( id ) + '?section=theory';
        const row = previous.split( '\n' ).find( ( line ) => line.includes( '[' + earlier + ']' ) );
        assert( row?.includes( route( current ) ), k );
        assert.match(
            row,
            /\/blob\/[a-f0-9]{40}\/kernel\/NonLocalLib\/Application\/\w+\.lean#L\d+-L\d+/,
        );
        assert.equal(
            archived.claims.find( ( c ) => c.id === earlier ).extractionStatus,
            'repaired_statement',
        );
        assert(
            archived.edges.some(
                ( e ) => e.kind === 'repairs' && e.from === earlier && e.to === current,
            ),
        );
        assert.equal(
            site.claims.find( ( c ) => c.id === current ).extractionStatus,
            'full_text_statement',
        );
        assert.equal( index.resolve( route( current ) ).claimId, current );
        assert.equal( index.resolve( route( earlier ) ).invalidTarget, true );
        assert.equal( site.kernel.byClaim[ earlier ], undefined );
        assert( !site.evidence.some( ( e ) => e.claimId === earlier ) );
        const active = site.kernel.byClaim[ current ];
        assert.equal( active.kind, 'full' );
        const proof = site.evidence.find(
            ( e ) => e.claimId === current && e.kind === 'formal' && e.status === 'passed',
        );
        assert( proof.summary.includes( active.primary ) );
        assert( !row.includes( proof.url ) );
    }
} );

test( 'The assumptions for weighted traces, zero data and vanishing loads stay with the revised claims', () => {
    const revision = ( key ) => {
        const item = site.claims.find( ( c ) => c.id === key + '@2' );
        assert.equal( item.extractionStatus, 'repaired_statement' );
        assert( !site.claims.some( ( c ) => c.id === key + '@1' ) );
        assert(
            archived.edges.some(
                ( e ) => e.kind === 'repairs' && e.from === item.id && e.to === key + '@1',
            ),
        );
        return item;
    };
    for ( const key of [ 'G8-t2-7', 'G8-t2-10' ] ) {
        const conditions = revision( key ).assumptions.join( ' ' );
        assert.match( conditions, /bounded and connected/ );
        assert.match( conditions, /nonempty finite set of interior labels/ );
    }
    assert.match( revision( 'E5-t2-6' ).statement, /not identically zero/ );
    const load = revision( 'F4-t8-7' ).statement;
    assert( load.includes( 'u\\ge\\Gamma' ) && load.includes( 'F_j>0' ) );
} );

test( 'Printed premises and Atlas additions have separate records and no inherited reviews', () => {
    const printed = site.claims.find( ( c ) => c.id === 'C2-P7.1@2' );
    const revised = site.claims.find( ( c ) => c.id === 'C2-P7.2@2' );
    assert.equal( printed.extractionStatus, 'full_text_statement' );
    assert( printed.assumptions.some( ( a ) => a.includes( '(7.8)' ) ) );
    assert.equal( revised.extractionStatus, 'repaired_statement' );
    assert( revised.assumptions.some( ( a ) => a.includes( 'Added by the Atlas' ) ) );
    const time = site.claims.find( ( c ) => c.id === 'H8-t2-1@2' );
    assert( time.scope.includes( 'conditional' ) && time.scope.includes( 'spatial estimates open' ) );
    const fixed = site.claims.find( ( c ) => c.id === 'H8-t5-3@2' );
    const layer = site.claims.find( ( c ) => c.id === 'N3-l3-8@2' );
    assert( fixed.statement.includes( 'C_T' ) && fixed.title.includes( 'fixed' ) );
    assert( layer.statement.includes( '19 A' ) && layer.scope.includes( 'half' ) );
    const paths = [ '2-5', '2-7', '2-9', '3-12', '4-5', '3-8', '3-13' ].map( ( suffix ) =>
        site.claims.find( ( c ) => c.id === 'N2-theorem-' + suffix + '@2' ),
    );
    assert( paths[ 0 ].assumptions.some( ( a ) => a.includes( 'relatively compact' ) ) );
    assert( paths[ 1 ].assumptions.some( ( a ) => a.includes( 'closed in' ) ) );
    assert( paths[ 2 ].assumptions.some( ( a ) => a.includes( 'each prescribed path' ) ) );
    assert( paths[ 3 ].assumptions.some( ( a ) => a.includes( 'same degrees' ) ) );
    assert( paths[ 4 ].statement.includes( 'd+2' ) );
    paths.push( site.claims.find( ( c ) => c.id === 'N2-lemma-3-3@2' ) );
    for ( const c of paths.slice( 5 ) )
        assert( c.assumptions.some( ( a ) => a.includes( 'continuous graph' ) ) );
    for ( const c of [ time, fixed, layer, ...paths ] ) {
        assert.equal( c.extractionStatus, 'repaired_statement' );
        assert( !site.kernel.byClaim[ c.id.replace( '@2', '@1' ) ] );
    }
    for ( const c of [ printed, revised, time, fixed, layer, ...paths ] ) {
        assert(
            archived.edges.some(
                ( e ) => e.kind === 'repairs' && e.from === c.id && e.to === c.id.replace( '@2', '@1' ),
            ),
        );
        assert( site.kernel.byClaim[ c.id ] );
        assert(
            !site.reviews.some(
                ( r ) =>
                    r.claimId === c.id &&
                    archived.reviews.some(
                        ( x ) => x.claimId === c.id.replace( '@2', '@1' ) && x.id === r.id,
                    ),
            ),
        );
    }
    const malformed = structuredClone( raw );
    malformed.claims.find( ( c ) => c.id === revised.id ).reviewNotes = [];
    assert.throws( () => validate( malformed ), /Atlas revision/ );
} );

test( 'Only documented issue propagation reaches other versions, including cycles', () => {
    const root = { id: 'P-x@1', verdict: 'refuted' };
    const edges = [
        { from: 'B-b@1', to: 'A-a@1', kind: 'propagates_issue' },
        { from: 'A-a@1', to: 'P-x@1', kind: 'propagates_issue' },
        { from: 'A-a@1', to: 'B-b@1', kind: 'propagates_issue' },
        { from: 'D-b@1', to: 'B-b@1', kind: 'uses' },
        { from: 'P-x@2', to: 'P-x@1', kind: 'repairs' },
        { from: 'Q', to: 'P', kind: 'cites' },
    ];
    assert.deepEqual( affectedResults( [ root ], edges ), new Set( [ 'P-x@1', 'A-a@1', 'B-b@1' ] ) );
} );

test( 'Every review retains its original color across the paper and matrix, independently of Lean', () => {
    const without = { ...site, kernel: null };
    const statuses = new Map();
    for ( const paper of without.papers )
        for ( const [ section, entries ] of Object.entries( contributions( without, paper.id ) ) )
            for ( const row of entries ) statuses.set( section + row.claim.id, row.status );
    for ( const row of rows ) {
        const version = row.claim.id;
        assert.equal( row.status, statuses.get( row.section + version ) );
        const marks = resultMarks( row );
        const kind = site.kernel.byClaim[ version ]?.kind;
        if ( kind && row.section === 'theory' ) assert( marks.includes( kind ) );
        else assert( !marks.some( ( m ) => [ 'step', 'model', 'experiment' ].includes( m ) ) );
        if ( !row.evidence.some( ( e ) => e.kind === 'formal' && e.status === 'passed' ) )
            assert( !marks.includes( 'full' ) );
    }
    const model = rows.find(
        ( row ) => row.section === 'theory' && site.kernel.byClaim[ row.claim.id ]?.kind === 'model',
    );
    assert( model );
    const mixed = rows.find( ( row ) => row.claim.id === 'H5-t4-1@1' );
    assert.deepEqual( resultMarks( mixed ), [ 'step' ] );
    const scopes = new Map( mixed.lean.declarations.map( ( d ) => [ d.name, d.kind ] ) );
    assert.equal( scopes.get( 'NonLocalLib.Application.H5.augmented_composition' ), 'model' );
    assert.equal( scopes.get( 'NonLocalLib.Application.H5Path.theorem41' ), 'step' );
    const step = rows.find( ( row ) => row.claim.id === 'H5-t3-2@1' );
    assert.deepEqual( resultMarks( model ), [ 'model' ] );
    assert.deepEqual( resultMarks( step ), [ 'step' ] );
    const names = step.lean.declarations.map( ( d ) => d.name );
    assert.deepEqual( names, site.kernel.byClaim[ step.claim.id ].names );
    assert( names.includes( 'NonLocalLib.Application.H5RoundTwo.age_compose' ) );
    assert( names.includes( 'NonLocalLib.Application.H5RoundTwo.age_preserves_one_iff' ) );
    assert.deepEqual( resultMarks( { ...step, lean: model.lean } ), [] );
    assert.match( markDescription( { ...step, lean: undefined } ), /unavailable/ );
    assert.equal( markCounts( [ model, step ] ).length, 2 );
} );

test( 'The existing Lean verdict is used only for a reviewed complete result', () => {
    const full = rows.find( ( row ) => row.claim.id === 'F7-result-3@1' );
    const next = rows.find( ( row ) => row.claim.id === 'F7-result-4@1' );
    assert.equal( next.status, 'lean' );
    assert.deepEqual( resultMarks( next ), [ 'full' ] );
    assert.deepEqual( resultMarks( { ...full, evidence: next.evidence } ), [] );
    const partial = rows.find( ( row ) => row.claim.id === 'H5-t3-2@1' );
    assert.equal( full.status, 'lean' );
    assert.deepEqual( resultMarks( full ), [ 'full' ] );
    assert.deepEqual( resultMarks( { ...full, evidence: [] } ), [] );
    assert.deepEqual( resultMarks( { ...full, evidence: partial.evidence } ), [] );
    assert.deepEqual( resultMarks( partial ), [ 'step' ] );
    assert.notEqual( partial.status, 'lean' );
    assert( full.reviews.some( ( row ) => row.method === 'ai_review' && row.purpose === 'correctness' ) );
    const paperRows = contributions( site, 'F7' ).theory;
    const reading = paperRows.find( ( row ) => row.claim.id === full.claim.id );
    assert.deepEqual(
        reading.assessments,
        full.reviews.filter( ( r ) => r.purpose === 'correctness' ),
    );
} );

test( 'The plotted multiplier keeps its Lean references separate from numerical reproduction', () => {
    const item = rows.find( ( r ) => r.claim.id === 'N9-result-7@1' );
    assert.equal( item.section, 'numerical' );
    assert.equal( leanMark( item.lean, item.claim.id ), 'step' );
    assert.deepEqual( resultMarks( item ), [ 'some' ] );
    assert.equal(
        item.lean.declarations[ 0 ].name,
        'NonLocalLib.Application.N9.LocalLimit.WeakKernels.figureCrossings',
    );
    assert.equal( item.lean.declarations[ 0 ].kind, 'step' );
    assert.equal(
        item.lean.declarations.find( ( d ) => d.name === 'NonLocalLib.Application.N9Zeros.crossing' )
            .kind,
        'model',
    );
    const unproven = {
        ...item.lean,
        declarations: item.lean.declarations.filter( ( d ) => d.kind === 'model' ),
    };
    assert.equal( leanMark( unproven, item.claim.id ), null );
    assert.deepEqual( resultMarks( { ...item, lean: unproven } ), [ 'some' ] );
} );

test( 'The two abstract summaries carry explicit theorem statements in the release', () => {
    for ( const id of [ 'N9-result-1@2', 'S15-result-1@2' ] ) {
        const c = site.claims.find( ( c ) => c.id === id );
        assert.equal( c.extractionStatus, 'repaired_statement' );
        assert(
            c.number.includes( 'Theorem' ) &&
                ( c.locator.includes( 'pp.' ) || c.locator.includes( 'p. 617' ) ),
        );
        assert( c.assumptions.length >= 4 );
        assert( !site.reviews.some( ( r ) => r.claimId === id ) );
    }
} );

test( 'M10 Theorem 2.4 still cites the printed Theorem 2.2 when both versions are visible', () => {
    const record = ( id ) => rows.find( ( row ) => row.claim.id === id );
    const from = record( 'M10-t2-4@1' );
    const printed = record( 'M10-t2-2@1' );
    const revision = record( 'M10-t2-2@2' );
    const references = ( sites ) =>
        textMentions( sites )
            .filter( ( link ) => link.from === from )
            .map( ( link ) => link.to.claim.id );
    assert.deepEqual( references( [ from, printed, revision ] ), [ printed.claim.id ] );
    assert.deepEqual( references( [ revision, printed, from ] ), [ printed.claim.id ] );
    for ( const change of [
        { id: 'M10-other@2' },
        { sourceVersion: 'Another edition' },
        { sourceUrl: 'https://example.org/other' },
        { extractionStatus: 'full_text_statement' },
    ] ) {
        const other = { ...revision, claim: { ...revision.claim, ...change } };
        assert.deepEqual( references( [ from, printed, other ] ), [] );
    }
} );

test( 'A full proof of a co-listed revision leaves the earlier model or step intact', () => {
    const versions = [
        [ 'A7-t1', 'step', 'A7.Fifth.coefficient_test' ],
        [ 'A7-t2', 'step', 'A7.Fifth.exterior_law' ],
        [ 'A7-t3', 'step', 'A7.Fifth.neumann_law' ],
        [ 'A7-t4-2', 'step', 'A7.Threshold.sharp_threshold' ],
        [ 'A7-t5-1', 'step', 'A7.Fifth.clock_criterion' ],
        [ 'B8-t4-1', 'step', 'B8.Jump.sign_alternative' ],
        [ 'C9-t1-17', 'step', 'C9.Direct.minimum_and_exterior' ],
        [ 'C9-t1-18', 'step', 'C9.Direct.equation_and_exterior' ],
        [ 'E8-t2-2', 'step', 'E8.Pulse.noncompact' ],
        [ 'G7-t1', 'step', 'G7.Endpoint.endpoint_limit' ],
        [ 'G7-t2', 'step', 'G7.Endpoint.endpoint_holder' ],
        [ 'G7-t8', 'step', 'G7.Flux.graph_expansion' ],
        [ 'G8-t4-1', 'step', 'G8.PowerBarrier.label_estimates' ],
        [ 'G8-t4-5', 'step', 'G8.Debias.interior_consistency' ],
        [ 'M10-t2-1', 'step', 'M10.Flow.phase_and_triple' ],
        [ 'M10-t2-2', 'step', 'M10.Flow.local_branches' ],
        [ 'M10-t2-4', 'step', 'M10.Flow.regular_branches' ],
        [ 'M11-t3-2', 'step', 'M11.Stability.load_spaces' ],
        [ 'M11-t3-3', 'step', 'M11.Limit.neumann_branches' ],
        [ 'N11-t5', 'step', 'N11.Critical.order_comparison' ],
        [ 'P2-result-1', 'model', 'P2.Constitutive.neighborhood_laws' ],
        [ 'P2-result-2', 'step', 'P2.Body.momentum_law' ],
        [ 'P2-result-4', 'step', 'P2.Energy.external_work' ],
        [ 'P4-result-1', 'model', 'P4.Body.volume_equilibrium' ],
        [ 'P4-result-2', 'model', 'P4.Navier.navier_limit' ],
        [ 'P5-result-1', 'model', 'P5.equilibrium' ],
    ];
    const formal = ( id ) => site.evidence.filter( ( e ) => e.claimId === id && e.kind === 'formal' );
    const records = new Map( rows.map( ( row ) => [ row.claim.id, row ] ) );
    for ( const [ name, earlier, theorem ] of versions ) {
        const old = records.get( name + '@1' );
        const next = records.get( name + '@2' );
        assert.equal( old.lean.kind, earlier );
        assert.deepEqual( resultMarks( old ), [ earlier ] );
        assert.equal( formal( old.claim.id ).length, 0 );
        assert.equal( next.claim.extractionStatus, 'repaired_statement' );
        assert.equal( next.claim.sourceVersion, old.claim.sourceVersion );
        assert.equal( next.claim.sourceUrl, old.claim.sourceUrl );
        assert( next.claim.reviewNotes.length && next.claim.scope );
        assert(
            site.edges.some(
                ( edge ) =>
                    edge.kind === 'repairs' &&
                    edge.from === next.claim.id &&
                    edge.to === old.claim.id,
            ),
        );
        assert.equal( next.lean.primary, 'NonLocalLib.Application.' + theorem );
        assert.deepEqual( resultMarks( next ), [ 'full' ] );
        const [ primary, ...steps ] = next.lean.declarations;
        assert.equal( primary.name, next.lean.primary );
        assert.equal( primary.kind, 'full' );
        assert( steps.every( ( d ) => d.kind === 'step' ) );
        const evidence = formal( next.claim.id );
        assert.equal( evidence.length, 1 );
        assert( evidence[ 0 ].summary.includes( primary.name ) );
        assert( evidence[ 0 ].summary.includes( 'Atlas revision' ) );
    }
} );

test( 'Evidence bookmarks without a version retain their earlier selection', () => {
    const pages = createPageIndex( site );
    const previous = {
        P4: 'P4-result-3@1',
        P2: 'P2-result-3@1',
        E8: 'E8-t2-5@2',
        A7: 'A7-t2-1@1',
        G7: 'G7-t3@1',
    };
    for ( const paper of [ ...Object.keys( previous ), 'P5', 'N11', 'B8', 'M10', 'M11' ] ) {
        const page = pages.resolve( '#' + paper + '/2' );
        assert.equal( page.paper.id, paper );
        assert.equal( page.claimId, previous[ paper ], paper );
    }
    for ( const edge of site.edges.filter( ( e ) => e.kind === 'repairs' ) ) {
        for ( const id of [ edge.from, edge.to ] ) {
            const paper = site.claims.find( ( c ) => c.id === id ).paperId;
            const page = pages.resolve(
                '#paper/' + paper + '/' + encodeURIComponent( id ) + '?section=theory',
            );
            assert.equal( page.claimId, id );
            assert.equal( page.claimSection, 'theory' );
        }
    }
} );

test( 'Fracture bounds keep the source text and attach the proof to its exact revision', () => {
    for ( const [ stem, leaf, note ] of [
        [ 'P19-t6-4', 'finite_subsequence_lower', 'same subsequence' ],
        [ 'P18-t3-1', 'normalized_limit', 'whole-neighborhood normalization' ],
    ] ) {
        const old = archived.claims.find( ( c ) => c.id === stem + '@1' );
        const current = site.claims.filter( ( c ) => c.id.startsWith( stem + '@' ) );
        assert.equal( old.extractionStatus, 'full_text_statement' );
        assert.deepEqual(
            current.map( ( c ) => c.id ),
            [ stem + '@2' ],
        );
        const [ item ] = current;
        assert.equal( item.number, old.number );
        assert.equal( item.sourceVersion, old.sourceVersion );
        assert.equal( item.sourceUrl, old.sourceUrl );
        assert.equal( item.extractionStatus, 'repaired_statement' );
        assert( item.scope.includes( note ) );
        assert(
            archived.edges.some(
                ( e ) =>
                    e.kind === 'repairs' &&
                    e.from === item.id &&
                    e.to === old.id &&
                    e.rationale.trim(),
            ),
        );
        assert( !Object.hasOwn( site.kernel.byClaim, old.id ) );
        const link = site.kernel.byClaim[ item.id ];
        assert.equal( link.kind, 'full' );
        assert( link.primary.endsWith( '.' + leaf ) );
        assert.equal( link.names[ 0 ], link.primary );
    }
} );

test( 'The full slice characterization stays at its original version', () => {
    const id = 'P19-t6-8@1';
    const original = archived.claims.find( ( c ) => c.id === id );
    const item = site.claims.find( ( c ) => c.id === id );
    assert.equal( item.extractionStatus, 'full_text_statement' );
    assert.equal( item.statement, original.statement );
    assert.deepEqual( item.assumptions, original.assumptions );
    assert.equal( site.kernel.byClaim[ id ].kind, 'full' );
    assert( site.kernel.byClaim[ id ].primary.endsWith( '.one_dimensional_restrictions' ) );
} );

test( 'Boundary costs and force conventions belong to their own numbered revisions', () => {
    for ( const [ stem, leaf, note ] of [
        [ 'P19-t5-2', 'dynamic_fracture', 'inner layer bound' ],
        [ 'P19-t5-3', 'pointwise_work', 'full boundary jump term' ],
        [ 'P19-t5-4', 'extension_dynamics', 'factor two' ],
        [ 'P19-t6-5', 'body_limit', 'half the cost' ],
        [ 'P19-t6-7', 'cohesive_work', 'factor two' ],
        [ 'P19-t7-1', 'body_gamma', 'half the boundary jump cost' ],
        [ 'P18-t3-2', 'antiplane_work', 'angular integral' ],
    ] ) {
        const old = archived.claims.find( ( c ) => c.id === stem + '@1' );
        const current = site.claims.filter( ( c ) => c.id.startsWith( stem + '@' ) );
        assert.equal( old.extractionStatus, 'full_text_statement' );
        assert.deepEqual(
            current.map( ( c ) => c.id ),
            [ stem + '@2' ],
        );
        const [ item ] = current;
        assert.equal( item.number, old.number );
        assert.equal( item.sourceVersion, old.sourceVersion );
        assert.equal( item.sourceUrl, old.sourceUrl );
        assert.equal( item.extractionStatus, 'repaired_statement' );
        assert( item.scope.includes( note ) );
        assert(
            archived.edges.some(
                ( e ) =>
                    e.kind === 'repairs' &&
                    e.from === item.id &&
                    e.to === old.id &&
                    e.rationale.trim(),
            ),
        );
        assert( !Object.hasOwn( site.kernel.byClaim, old.id ) );
        const link = site.kernel.byClaim[ item.id ];
        assert.equal( link.kind, 'full' );
        assert( link.primary.endsWith( '.' + leaf ) );
        assert.equal( link.names[ 0 ], link.primary );
    }
} );

test( 'Phase field compactness and the antiplane force limit keep the original statements', () => {
    for ( const [ id, name ] of [
        [ 'P19-t7-2@1', 'phase_sobolev' ],
        [ 'P18-t3-4@1', 'wave_integrals' ],
        [ 'P18-t4-4@1', 'disk_pairing' ],
    ] ) {
        const original = archived.claims.find( ( c ) => c.id === id );
        const item = site.claims.find( ( c ) => c.id === id );
        assert.equal( item.extractionStatus, 'full_text_statement' );
        assert.equal( item.statement, original.statement );
        assert.deepEqual( item.assumptions, original.assumptions );
        assert.equal( site.kernel.byClaim[ id ].kind, 'full' );
        assert( site.kernel.byClaim[ id ].primary.endsWith( '.' + name ) );
    }
} );

test( 'A documented repair keeps its index entry without restoring the superseded version', () => {
    for ( const paperId of [ 'M5', 'L12' ] ) {
        const id = paperId + '-t3-1';
        const paper = site.papers.find( ( p ) => p.id === paperId );
        const archivedClaim = archived.claims.find( ( c ) => c.id === id + '@1' );
        assert.equal( archivedClaim.extractionStatus, 'full_text_statement' );
        assert( paper.theoremIndex.includes( archivedClaim.number ) );
        assert( !site.claims.some( ( c ) => c.id === archivedClaim.id ) );
        assert( site.claims.some( ( c ) => c.id === id + '@2' && c.number === archivedClaim.number ) );
    }
    const missing = structuredClone( raw );
    missing.edges = missing.edges.filter( ( e ) => e.kind !== 'repairs' || e.from !== 'L12-t3-1@2' );
    assert( !publicData( missing ).papers.some( ( p ) => p.id === 'L12' ) );
} );

test( 'Critical and signed-kernel revisions state the quantitative restrictions', () => {
    const c9 = site.claims.find( ( c ) => c.id === 'C9-t1-10@2' );
    const c13 = site.claims.find( ( c ) => c.id === 'C13-t2-2@2' );
    const signed = site.claims.find( ( c ) => c.id === 'L1-result-1@2' );
    for ( const claim of [ c9, c13, signed ] ) {
        assert.equal( claim.extractionStatus, 'repaired_statement' );
        assert.equal( claim.verdict, 'unreviewed' );
    }
    assert.deepEqual( c9.assumptions, c13.assumptions );
    assert( c9.assumptions.some( ( a ) => a.includes( 'measurable real source' ) && a.includes( '|g|' ) ) );
    assert( c13.scope.includes( 'critical branch only' ) );
    assert( signed.assumptions.some( ( a ) => a.includes( 'A+G<' ) ) );
} );

test( 'Revised exterior data, stability bounds and local inequalities retain their restrictions', () => {
    assert( !site.claims.find( ( r ) => r.id === 'N19-t2-9@2' ).statement.includes( 'horizontal' ) );
    assert( site.claims.find( ( r ) => r.id === 'L12-t3-1@2' ).statement.includes( 'common constant' ) );
    for ( const [ id, change ] of [
        ...[ '4.1', '4.8', '4.10', '5.1', '5.6' ].map( ( i ) => [ 'S12-T' + i, 'interior grid values' ] ),
        ...[ '5.1', '5.6' ].map( ( i ) => [ 'S12-T' + i, 'Each coordinate reflection' ] ),
        ...[ '4.10', '5.6' ].map( ( i ) => [ 'S12-T' + i, 'fixed extension' ] ),
        [ 'S12-T4.8', 'open collar' ],
        [ 'C9-t3-3', 'sp<N' ],
        [ 'F10-t3-9', 'to be bounded' ],
        [ 'M5-t3-1', 'first update' ],
    ] ) {
        const c = site.claims.find( ( row ) => row.id === id + '@2' );
        assert.equal( c.extractionStatus, 'repaired_statement' );
        assert(
            c.assumptions.some( ( a ) => a.includes( change ) ),
            id + ' needs ' + change,
        );
    }
} );

test( 'Revised derivative, collocation and cubic estimates retain the new hypotheses', () => {
    for ( const [ id, change ] of [
        ...[ 'C2-P5.6', 'C2-C5.4', 'C2-C5.5', 'C2-L5.2' ].map( ( id ) => [
            id,
            'symmetric principal value',
        ] ),
        ...[ 'S12-L4.7', 'S12-L4.9', 'S12-L5.5' ].map( ( id ) => [ id, 'interior grid values' ] ),
        ...[ 'S12-L5.4', 'S12-L5.5' ].map( ( id ) => [ id, 'Each coordinate reflection' ] ),
        [ 'S02-theorem-4', 'H^3' ],
        [ 'C9-t1-4', 'footnote 1' ],
    ] ) {
        const c = site.claims.find( ( row ) => row.id === id + '@2' );
        assert.equal( c.extractionStatus, 'repaired_statement' );
        assert(
            c.assumptions.some( ( a ) => a.includes( change ) ),
            id + ' needs ' + change,
        );
    }
} );

test( 'The signed Cartesian scheme includes all nonzero interpolation weights', () => {
    for ( const n of [ 2, 4, 5 ] ) {
        const c = site.claims.find( ( r ) => r.id === 'S15-result-' + n + '@2' );
        assert.equal( c.extractionStatus, 'repaired_statement' );
        assert( c.assumptions.some( ( a ) => a.includes( 'every positive weight' ) ) );
        if ( n !== 2 ) assert( c.assumptions.some( ( a ) => a.includes( 'every exterior node' ) ) );
    }
} );

test( 'Numerical tiles, descriptions and legends use only recorded runs, even with Lean links', () => {
    const numerical = rows.filter( ( r ) => r.section === 'numerical' );
    assert( numerical.some( ( r ) => r.lean?.kind && !numericalMark( r ) ) );
    for ( const row of numerical ) {
        const run = numericalMark( row );
        const expected = run ? [ run ] : [];
        assert.deepEqual( resultMarks( row ), expected );
        assert.deepEqual( resultMarks( { ...row, lean: undefined } ), expected );
        assert.deepEqual( resultMarks( { ...row, evidence: [] } ), [] );
        assert.doesNotMatch( markDescription( row ), /Lean/i );
        assert.doesNotMatch( resultDescription( row ), /Lean|Reproducible.*Reproducible/i );
        assert.equal( markDescription( row ), markDescription( { ...row, lean: undefined } ) );
    }
    const totals = [ 'some', 'run' ].map( ( key ) => ( {
        key,
        count: numerical.filter( ( r ) => numericalMark( r ) === key ).length,
    } ) );
    assert.deepEqual( markCounts( numerical ), totals );
    const theory = rows.filter( ( r ) => r.section === 'theory' );
    assert.deepEqual( markCounts( rows ), [ ...markCounts( theory ), ...totals ] );
} );

test( 'The numerical badge requires independent evidence tied to exactly this experiment', () => {
    const demo = rows.find( ( r ) => r.claim.id === 'N3-interior-demo@1' );
    assert.equal( leanMark( demo.lean, demo.claim.id ), 'experiment' );
    assert.deepEqual( resultMarks( demo ), [ 'run' ] );
    assert.equal( numericalDetailMark( demo ), 'run' );
    const other = rows.find( ( r ) => r.section === 'numerical' && r.lean?.kind && r !== demo );
    assert( other );
    assert( !resultMarks( { ...other, evidence: demo.evidence } ).includes( 'run' ) );
    const check = { ...demo.evidence.find( ( e ) => e.kind === 'numerical' ), claimId: other.claim.id };
    const marks = ( fields ) => resultMarks( { ...other, evidence: [ { ...check, ...fields } ] } );
    assert( marks( {} ).includes( 'some' ) );
    const withPartial = { ...site, evidence: [ check ] };
    const reading = contributions( withPartial, other.claim.paperId ).numerical.find(
        ( r ) => r.claim.id === check.claimId,
    );
    for ( const m of [ 4, 8, 16, 32 ] ) {
        const exported = interiorRunScope( m );
        assert.equal( exported.claimId, demo.claim.id );
        assert.equal( exported.usesRecordedParameters, m === 8 );
        assert.equal( exported.recordedPointsPerSide, 8 );
    }
    assert( resultMarks( reading ).includes( 'some' ) );
    assert.notEqual( reading.status, 'reproducible' );
    assert( !marks( { status: 'failed' } ).includes( 'some' ) );
    assert( !marks( { artifactSha256: '' } ).includes( 'some' ) );
    assert( !resultMarks( { ...demo, section: 'theory' } ).includes( 'run' ) );
} );

test( 'Library filters count only theoretical proofs and separate links to numerical examples', () => {
    const counts = libraryCoverage( site.claims, site.kernel );
    const numerical = site.claims.filter(
        ( c ) => c.section === 'numerical' && site.kernel.byClaim[ c.id ],
    );
    assert.equal( counts.numerical, numerical.length );
    assert( counts.numerical > 0 );
    assert.equal(
        Object.values( counts ).reduce( ( sum, n ) => sum + n, 0 ),
        site.claims.length,
    );
    for ( const c of numerical )
        assert.equal( libraryScope( c, site.kernel.byClaim[ c.id ] ), 'numerical' );
    for ( const kind of [ 'full', 'step', 'model' ] ) {
        const expected = rows.filter(
            ( row ) => row.section === 'theory' && resultMarks( row ).includes( kind ),
        );
        assert.equal( counts[ kind ], expected.length );
    }
    const draft = { id: 'new@1', section: 'theory' };
    const missing = libraryCoverage( [ ...site.claims, draft ], site.kernel );
    assert.equal( missing.missing, counts.missing + 1 );
    assert.equal( libraryScope( draft, null ), null );
} );

test( 'Graph clustering uses the same ranks on both sides only in the reviewed revisions', () => {
    for ( const [ stem, proof, model ] of [
        [ 'G6-t1-2', 'ordered_unnormalized', 'G6Energies.eigenvalue_factor' ],
        [ 'G6-t1-5', 'ordered_symmetric', 'G6Rows.normalized_limit' ],
    ] ) {
        const old = archived.claims.find( ( c ) => c.id === stem + '@1' );
        const current = site.claims.filter( ( c ) => c.id.startsWith( stem + '@' ) );
        assert.equal( old.extractionStatus, 'full_text_statement' );
        assert.deepEqual(
            current.map( ( c ) => c.id ),
            [ stem + '@2' ],
        );
        const [ item ] = current;
        assert.equal( item.number, old.number );
        assert.equal( item.sourceUrl, old.sourceUrl );
        assert.equal( item.sourceVersion, old.sourceVersion );
        assert.equal( item.extractionStatus, 'repaired_statement' );
        assert.match( item.scope, /both orderings begin at zero/ );
        assert( item.assumptions.some( ( a ) => a.includes( 'global $k$-means minimum' ) ) );
        assert(
            archived.edges.some(
                ( e ) =>
                    e.kind === 'repairs' &&
                    e.from === item.id &&
                    e.to === old.id &&
                    e.rationale.trim(),
            ),
        );
        assert( !Object.hasOwn( site.kernel.byClaim, old.id ) );
        const link = site.kernel.byClaim[ item.id ];
        assert.equal( link.kind, 'full' );
        assert.equal( link.primary, 'NonLocalLib.Application.G6.Physical.' + proof );
        assert.deepEqual( link.models, [ 'NonLocalLib.Application.' + model ] );
        assert.equal( link.names.length, 4 );
    }
} );
