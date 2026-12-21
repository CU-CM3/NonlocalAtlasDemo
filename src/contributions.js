import { claimSection, orderedClaims, readingReviews } from './reading.js';
import { resultNumber } from './result-numbers.js';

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
    unchecked: 'No correctness check or other qualifying evidence is recorded for this version. A source transcription alone does not count.',
    inconclusive: 'A correctness review took place and left a specific question open.',
    concern: 'A review or test found a problem. Read the evidence to see which step it affects.',
    refuted: 'A negative review cites a verified counterexample to this version of the statement. Other results are assessed separately.',
    fixed: 'A separate check supports a proposed correction only. The original issue remains on record.',
    positive:
        'A provisional positive assessment. One favorable AI review can suffice. Check the assumptions and any conditions before relying on it.',
    supported: 'This version has a supported verdict or a passed analytical evidence record. Read the argument and its scope. Expert approval and Lean verification are separate checks.',
    expert: 'An expert approved this version in an analytical review.',
    lean: 'Lean checked the formal proof recorded in the Atlas. Compare the formal statement with the paper.',
    reproducible:
        'The recorded numerical test passed. Its scope can be narrower than the experiment in the paper.',
};

function confidence( { claim, reviews, evidence }, numerical, formalSystem ) {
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
    if ( numerical && passed( 'numerical' ) ) return 'reproducible';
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
                claim: mixed && numerical ? { ...claim, title: claim.numericalTitle } : claim,
                code: resultCode( section, result[ section ].length ),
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
