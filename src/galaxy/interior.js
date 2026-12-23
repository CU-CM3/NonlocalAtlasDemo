import { experimentRows, interiorRunScope, pointCounts } from '../experiment.js';
import { isInteriorExperiment } from '../reading.js';

export function hasInteriorExperiment( site ) {
    return (
        site?.section === 'numerical' &&
        site.evidence.some(
            ( record ) => record.claimId === site.claim.id && isInteriorExperiment( record ),
        )
    );
}

// Reuse the reader's computation for both series. A user's run cannot change
// the archived evidence, the assessment or the building's color.
export function runInterior( site, m ) {
    if ( !hasInteriorExperiment( site ) || !pointCounts.includes( m ) ) return;
    const { claim } = site;
    return {
        experiment: 'Constant-kernel midpoint test at one interior point',
        ...interiorRunScope( m ),
        paperId: claim.paperId,
        claimId: claim.id,
        version: claim.version,
        locator: claim.locator,
        scope: claim.scope,
        parameters: { function: 'sin(pi*x)', x: 0.5, m },
        target: Math.PI ** 2,
        corrected: experimentRows( m, true ),
        uncorrected: experimentRows( m, false ),
    };
}

// The experiment halves delta at each step. Use the same logarithmic error
// scale at all four point counts, so changing m keeps the axes in place.
export const errorScale = [ '1', '0.1', '0.01', '0.001', '0.0001' ];
export function plotErrors( run ) {
    const points = run.corrected.map( ( { delta }, i ) => ( {
        radius: '1/' + Math.round( 1 / delta ),
        x: ( 100 * ( i + 0.5 ) ) / run.corrected.length,
        corrected: ( -100 * Math.log10( run.corrected[ i ].error ) ) / ( errorScale.length - 1 ),
        uncorrected: ( -100 * Math.log10( run.uncorrected[ i ].error ) ) / ( errorScale.length - 1 ),
    } ) );
    const paths = [ 'uncorrected', 'corrected' ].map( ( name ) => ( {
        name,
        positions: points.map( ( point ) => point.x + ',' + point[ name ] ).join( ' ' ),
    } ) );
    return { points, paths };
}
