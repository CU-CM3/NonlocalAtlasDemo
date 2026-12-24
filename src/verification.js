import { isStudyRecord, recordedStudy, studies } from './numerical.js';

// Tile fill is the historical assessment. A second, independent blue mark
// indicates exactly how much the identified check establishes.
export const marks = {
    step: {
        label: 'Lean · Partially verified',
        hint: 'Checked proof step under stated assumptions',
    },
    full: { label: 'Lean · Fully verified', hint: 'Full statement and assumptions checked' },
    model: { label: 'Lean · Model only', hint: 'Paper correspondence open' },
    experiment: { label: 'Lean · Example only', hint: 'Property of a worked example' },
    counterexample: { label: 'Lean · Counterexample', hint: 'Check the original hypotheses' },
    some: { label: 'Numerical · Partial', hint: 'Selected cases reproduced' },
    run: { label: 'Numerical · Reproducible', hint: 'Complete recorded experiment only' },
};

// The paper matrix reports proof coverage for theory only. The library
// additionally links mathematics associated with numerical examples.
export function libraryScope( claim, proof ) {
    if ( !proof ) return null;
    return claim.section === 'numerical' ? 'numerical' : proof.kind;
}

export function libraryCoverage( claims, kernel ) {
    const counts = {
        full: 0,
        step: 0,
        model: 0,
        experiment: 0,
        counterexample: 0,
        numerical: 0,
        missing: 0,
    };
    for ( const claim of claims ) {
        const key = libraryScope( claim, kernel.byClaim[ claim.id ] );
        counts[ key ?? 'missing' ]++;
    }
    return counts;
}

// A verified declaration can still be just a step in a proof. Counts of
// declarations, even multiple proofs under one ID, never imply completeness.
export function leanMark( record, id ) {
    if (
        !record ||
        record.claimId !== id ||
        !Array.isArray( record.declarations ) ||
        !record.declarations.length ||
        record.declarations.some( ( d ) => typeof d?.name !== 'string' || !d.name.trim() ) ||
        !/^[a-f0-9]{64}$/.test( record.receipt )
    )
        return null;
    if ( Object.hasOwn( record, 'models' ) ) {
        const { models, declarations } = record;
        if (
            record.kind !== 'full' ||
            !Array.isArray( models ) ||
            !models.length ||
            models.length >= declarations.length ||
            new Set( models ).size !== models.length ||
            models.some(
                ( name, i ) =>
                    !name ||
                    name === record.primary ||
                    name !== declarations[ declarations.length - models.length + i ].name,
            )
        )
            return null;
    }
    if (
        record.kind === 'full' &&
        ( !record.primary ||
            record.declarations[ 0 ].name !== record.primary ||
            record.declarations.some(
                ( d ) =>
                    d.kind !==
                    ( d.name === record.primary
                        ? 'full'
                        : record.models?.includes( d.name )
                          ? 'model'
                          : 'step' ),
            ) ||
            record.declarations.filter( ( d ) => d.name === record.primary ).length !== 1 )
    )
        return null;
    if (
        record.kind === 'step' &&
        ( record.declarations[ 0 ].kind !== 'step' ||
            record.declarations.some( ( d ) => ![ 'step', 'model' ].includes( d.kind ) ) )
    )
        return null;
    return [ 'full', 'step', 'model', 'experiment', 'counterexample' ].includes( record.kind )
        ? record.kind
        : null;
}

// A run is scoped to an exact result version and artifact. The interior
// midpoint demo is reproducible in full, with no claim about boundary tests.
export function numericalMark( { claim, evidence = [], section } ) {
    if ( section !== 'numerical' ) return null;
    const runs = evidence.filter( ( e ) => e.claimId === claim.id && e.kind === 'numerical' );
    if ( runs.some( ( r ) => r.status === 'failed' ) ) return null;
    if ( runs.some( ( r ) => isStudyRecord( r ) && !recordedStudy( r ) ) ) return null;
    const passed = runs.filter(
        ( r ) => r.status === 'passed' && r.scope?.trim() && /^[a-f0-9]{64}$/.test( r.artifactSha256 ),
    );
    const logged = passed.filter( isStudyRecord );
    if ( logged.length )
        return logged.length === 1 && claim.extractionStatus === 'full_text_statement'
            ? recordedStudy( logged[ 0 ] ).grade
            : null;
    if (
        passed.some(
            ( r ) =>
                claim.id === 'N3-interior-demo@1' &&
                r.id === 'evidence-N3-interior' &&
                r.widget === 'interior-midpoint' &&
                r.url === './data/experiment.json' &&
                claim.extractionStatus === 'derived_example',
        )
    )
        return 'run';
    return passed.length ? 'some' : null;
}

// A replay panel has its own grade next to the recorded run. Other numerical
// experiments, including the interior widget, need a stand-alone detail badge.
export function numericalDetailMark( row ) {
    return Object.hasOwn( studies, row.claim.id ) ? null : numericalMark( row );
}

export function resultMarks( row ) {
    // A linked theorem can concern the model behind a run. Only the recorded
    // experiment determines the badge on the numerical side of a result.
    if ( row.section === 'numerical' ) {
        const run = numericalMark( row );
        return run ? [ run ] : [];
    }
    const scope = leanMark( row.lean, row.claim.id );
    // Full verification needs an independent, exact-version formal evidence
    // record with checked fidelity. Issuing a kernel receipt never grants it.
    const formal =
        scope === 'full' &&
        row.section === 'theory' &&
        row.status === 'lean' &&
        row.evidence?.some(
            ( item ) =>
                item.claimId === row.claim.id &&
                item.kind === 'formal' &&
                item.status === 'passed' &&
                item.fidelity === 'checked' &&
                item.summary?.startsWith( 'Lean checked ' + row.lean.primary + '. ' ) &&
                item.noSorry === true &&
                /^[a-f0-9]{64}$/.test( item.artifactSha256 ) &&
                Array.isArray( item.axioms ) &&
                item.axioms.every( ( name ) =>
                    [ 'propext', 'Classical.choice', 'Quot.sound' ].includes( name ),
                ),
        );
    return scope && ( scope !== 'full' || formal ) ? [ scope ] : [];
}

export function markDescription( row ) {
    const items = resultMarks( row );
    const labels = items.map( ( key ) => marks[ key ].label );
    if ( row.section === 'numerical' ) return labels[ 0 ] || 'No verified numerical run';
    if ( !row.lean ) labels.unshift( 'Lean index unavailable' );
    else if ( !leanMark( row.lean, row.claim.id ) && !items.includes( 'full' ) )
        labels.unshift( 'No linked Lean proof' );
    return labels.join( ' · ' );
}

export function markCounts( rows ) {
    const totals = new Map();
    for ( const row of rows )
        for ( const key of resultMarks( row ) ) totals.set( key, ( totals.get( key ) || 0 ) + 1 );
    return Object.keys( marks )
        .filter( ( key ) => totals.has( key ) )
        .map( ( key ) => ( { key, count: totals.get( key ) } ) );
}
