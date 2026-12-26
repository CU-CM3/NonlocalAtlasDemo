import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { bindTarget, hash } from '../kernel/scripts/records.mjs';
import { runStudy } from '../src/replications.js';
import { studies, studyCommand, studyUrl, isStudyRecord, recordedStudy } from '../src/numerical.js';

function portableSource() {
    const program = readFileSync(
        new URL( '../src/replications.js', import.meta.url ),
        'utf8',
    ).replaceAll( '\r\n', '\n' );
    // CLI only in the downloaded, human-readable file. The web application
    // always calls its own static module. It never evaluates fetched text.
    return (
        program +
        [
            '',
            'const [ id, option ] = process.argv.slice( 2 );',
            "if ( !id ) console.log( 'Use node reproduce.mjs <claimId> [--alternate]\\n' + Object.keys( cases ).join( '\\n' ) );",
            "else console.log( JSON.stringify( runStudy( id, option === '--alternate' ), null, 2 ) );",
            '',
        ].join( '\n' )
    );
}

// A paper can have a different manuscript for its numerical example.
// With multiple editions, use only the one registered for this version.
export function numericalEdition( editions, claim ) {
    const paper = editions[ claim.paperId ];
    assert( paper, 'Missing numerical source for ' + claim.id );
    const candidates = [ paper, ...( paper.supportingEditions ?? [] ) ];
    const matches = candidates.filter(
        ( edition ) =>
            edition.sourceVersion === claim.sourceVersion &&
            edition.sourceUrl === claim.sourceUrl &&
            ( candidates.length === 1 || edition.steps.includes( claim.id ) ),
    );
    assert.equal( matches.length, 1, 'Ambiguous or missing numerical edition for ' + claim.id );
    return matches[ 0 ];
}

export function replayBundle( atlas ) {
    // Only a successful run over this exact edition may create a receipt.
    assert( !atlas.evidence.some( isStudyRecord ), 'Unexpected pre-existing numerical replay' );
    const editions = JSON.parse(
        readFileSync( new URL( '../kernel/editions.json', import.meta.url ), 'utf8' ),
    );
    const source = portableSource();
    const results = {};
    for ( const [ id, spec ] of Object.entries( studies ) ) {
        const claim = atlas.claims.find( ( c ) => c.id === id );
        if ( !claim ) continue; // e.g., a withdrawn version
        const target = bindTarget( atlas, id );
        assert.equal(
            target.fingerprint,
            spec.fingerprint,
            'Different numerical statement for ' + id,
        );
        assert.equal( claim.section, 'numerical' );
        assert.equal( claim.extractionStatus, 'full_text_statement' );
        const edition = numericalEdition( editions, claim );
        assert.equal( edition.sha256, spec.paperSha256 );
        assert.equal(
            atlas.papers.find( ( p ) => p.id === claim.paperId ).sourceSha256 ?? null,
            edition.atlasSha256,
        );
        if ( spec.grade === 'run' ) assert( edition.sha256, 'A full replay requires a pinned edition' );
        const run = runStudy( id );
        results[ id ] = {
            id,
            grade: spec.grade,
            fingerprint: target.fingerprint,
            paperSha256: edition.sha256,
            edition: claim.sourceVersion,
            url: claim.sourceUrl,
            locator: claim.locator,
            scope: spec.scope,
            run,
        };
    }
    const figure = results[ 'N3-figure-1@1' ];
    if ( figure ) {
        const py = readFileSync( new URL( './check-figure.py', import.meta.url ), 'utf8' ).replaceAll(
            '\r\n',
            '\n',
        );
        assert( py.includes( figure.paperSha256 ) );
        figure.figureCheck = py;
        figure.figureCheckSha256 = hash( py );
    }
    const body = JSON.stringify( { schema: 1, source, sourceSha256: hash( source ), results } ) + '\n';
    const artifactSha256 = hash( body );
    const evidence = Object.keys( results ).map( ( claimId ) => {
        const { summary, scope } = studies[ claimId ];
        const record = {
            id: 'replay-' + claimId,
            claimId,
            visibility: 'public',
            kind: 'numerical',
            status: 'passed',
            widget: 'numerical-replay',
            summary,
            scope,
            url: studyUrl,
            command: studyCommand( claimId ),
            environment: 'Node.js 22.12+ · IEEE 754 double precision · no external packages',
            artifactSha256,
        };
        assert( recordedStudy( record ) );
        return record;
    } );
    return { body, evidence };
}
