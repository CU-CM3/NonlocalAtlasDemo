import { claimSection, orderedClaims, readingReviews } from './reading.js';
import { proofRecord } from './kernel.js';
import { resultNumber } from './result-numbers.js';
import { markDescription, numericalMark } from './verification.js';

export const confidenceLabels = {
    unchecked: 'Unchecked',
    inconclusive: 'Inconclusive',
    concern: 'Concern',
    refuted: 'Refuted',
    fixed: 'Possibly correct after fix',
    positive: 'Possibly correct',
    supported: 'Supported',
    expert: 'Expert approved',
    lean: 'Lean verified',
    reproducible: 'Reproducible',
};

export const confidenceExplanations = {
    unchecked: 'No qualifying check yet. Transcription alone does not count.',
    inconclusive: 'A correctness review left a question open.',
    concern: 'A check found a problem. Inspect the affected step.',
    refuted: 'A negative review cites a checked counterexample for this version.',
    fixed: 'A separate check favors only the proposed correction. The original issue remains.',
    positive: 'Preliminary support. One favorable AI review can suffice.',
    supported: 'A supported verdict or passed analytical evidence. Check the scope and reviewer.',
    expert: 'An expert approved this version after analytical review.',
    lean: 'Lean checked a proof. Compare its statement with the paper.',
    reproducible: 'The recorded numerical test passed. Check its scope.',
};

// The dark numerical fill and its strip describe the same recorded run.
// Announce it once in the preview and accessible name.
export function resultDescription( row ) {
    const check = markDescription( row );
    if ( row.status === 'reproducible' && numericalMark( row ) === 'run' ) return check;
    return confidenceLabels[ row.status ] + ' · ' + check;
}

// Only the selected result can explain the evidence behind its color.
export function confidenceReason( { status, reviews, evidence } ) {
    if ( status === 'refuted' ) {
        const record = evidence.find(
            ( e ) =>
                e.kind === 'counterexample' &&
                e.status === 'passed' &&
                reviews.some( ( r ) => r.result === 'fail' && r.evidenceIds.includes( e.id ) ),
        );
        if ( record ) return record.summary;
    }
    if ( status === 'supported' ) {
        const review = reviews.find( ( r ) => r.method === 'analytical' && r.result === 'pass' );
        if ( review )
            return review.reviewer + '. Expert approval and Lean verification are separate checks.';
    }
    return confidenceExplanations[ status ];
}

function confidence( item, numerical, formalSystem ) {
    const { claim, reviews, evidence } = item;
    // A mixed record's verdict applies to its statement. Only experiments rate its numerical part.
    const verdict = numerical && claim.claimKind === 'mixed' ? null : claim.verdict;
    const checks = reviews.filter( ( r ) => r.method !== ( numerical ? 'formalization' : 'experiment' ) );
    const passed = ( kind ) => evidence.some( ( e ) => e.kind === kind && e.status === 'passed' );
    if ( verdict === 'refuted' ) return 'refuted';
    if (
        passed( 'counterexample' ) ||
        checks.some( ( review ) => review.result === 'fail' && !review.correction ) ||
        ( numerical && evidence.some( ( e ) => e.kind === 'numerical' && e.status === 'failed' ) )
    )
        return 'concern';
    if ( numerical && numericalMark( item ) === 'run' ) return 'reproducible';
    if ( !numerical && formalSystem === 'Lean' && passed( 'formal' ) ) return 'lean';
    if ( checks.some( ( review ) => review.correction ) ) {
        const unresolved = checks.some(
            ( r ) => r.purpose === 'correctness' && r.result === 'inconclusive' && !r.correction,
        );
        return unresolved ? 'inconclusive' : 'fixed';
    }
    if ( verdict === 'conditional' ) return 'positive';
    const approvals = checks.filter( ( review ) => review.result === 'pass' );
    if ( approvals.some( ( review ) => review.method === 'analytical' && review.expert === true ) )
        return 'expert';
    if ( verdict === 'supported' || passed( 'analytical' ) ) return 'supported';
    if ( approvals.length || ( !numerical && passed( 'formal' ) ) ) return 'positive';
    if ( checks.some( ( review ) => review.purpose === 'correctness' ) ) return 'inconclusive';
    return 'unchecked';
}

// The number belongs to a section in the paper reader. Filters and the
// order of the two columns in a comparison do not change it.
export function resultCode( section, index ) {
    return ( section === 'theory' ? 'T' : 'N' ) + ( index + 1 );
}

export function contributions( data, paperId ) {
    const claims = orderedClaims( data, paperId );
    const reviews = readingReviews( data, new Set( claims.map( ( claim ) => claim.id ) ) );
    const result = { theory: [], numerical: [] };
    for ( const claim of claims ) {
        const mixed = claim.claimKind === 'mixed';
        const sections = mixed ? [ 'theory', 'numerical' ] : [ claimSection( claim ) ];
        for ( const section of sections ) {
            const numerical = section === 'numerical';
            const item = {
                section,
                claim: mixed && numerical ? { ...claim, title: claim.numericalTitle } : claim,
                code: resultCode( section, result[ section ].length ),
                lean: proofRecord( data.kernel, claim.id ),
                numbering: resultNumber( claim, section ),
                reviews: reviews.filter(
                    ( r ) =>
                        r.claimId === claim.id &&
                        ( !mixed || ( r.method === 'experiment' ) === numerical ),
                ),
                evidence: ( data.evidence || [] ).filter(
                    ( e ) =>
                        e.claimId === claim.id &&
                        ( !mixed || ( e.kind === 'numerical' ) === numerical ),
                ),
            };
            item.status = confidence( item, numerical, data.scope?.formalSystem );
            item.assessments = item.reviews.filter( ( review ) => review.purpose === 'correctness' );
            result[ section ].push( item );
        }
    }
    return result;
}
