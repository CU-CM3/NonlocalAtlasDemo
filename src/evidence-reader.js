import {
    escapeText,
    rich,
    richList,
    claimSection,
    orderedClaims,
    readingReviews,
    reviewOutcome,
    reviewDetails,
    sourceReference,
    evidenceLink,
    isInteriorExperiment,
} from './reading.js';

const recordLabels = {
    formal: 'Formal evidence',
    experiment: 'Numerical experiment',
    numerical: 'Numerical evidence',
    analytical: 'Analytical evidence',
    counterexample: 'Counterexample',
};

export function evidenceItems( data, paperId ) {
    const claims = orderedClaims( data, paperId );
    const versions = new Map( claims.map( ( claim ) => [ claim.id, claim ] ) );
    const items = [];
    const represented = new Set();
    for ( const evidence of data.evidence || [] ) {
        const claim = versions.get( evidence.claimId );
        if ( !claim ) continue;
        items.push( {
            id: 'evidence:' + evidence.id,
            kind: isInteriorExperiment( evidence ) ? 'experiment' : evidence.kind,
            claim,
            evidence,
        } );
        represented.add( claim.id );
    }
    for ( const claim of claims ) {
        if ( represented.has( claim.id ) ) continue;
        const kind =
            claimSection( claim ) === 'numerical'
                ? 'numerical'
                : data.scope?.formalSystem
                  ? 'formal'
                  : 'claim';
        items.push( { id: kind + ':' + claim.id, kind, claim } );
    }
    return items;
}

function evidenceLabel( { kind, claim, evidence } ) {
    if ( evidence ) return recordLabels[ kind ];
    return escapeText( claim.number || claim.claimKind || 'Result' );
}

export function recordedChecks( reviews, claimId ) {
    const records = reviews.filter( ( review ) => review.claimId === claimId );
    if ( !records.length ) return '';
    const summaries = records.map(
        ( review ) => `<p>
        <b>${escapeText( review.reviewer )}</b> · ${escapeText( review.method.replaceAll( '_', ' ' ) )} · ${escapeText( reviewOutcome( review ) )}<br>${rich( review.notes )}
        <br><small>${rich( review.scope )}</small>
    </p>${reviewDetails( review )}`,
    );
    return '<h4>Recorded checks</h4>' + summaries.join( '' );
}

function reviewDisclosure( claim, reviews ) {
    return `<details class="evidence-check-notes">
        <summary>Review notes and assumptions</summary>
        <p>Claim verdict: ${escapeText( claim.verdict.replaceAll( '_', ' ' ) )}.</p>
        ${claim.reviewNotes?.length ? '<h4>Review notes</h4>' + richList( claim.reviewNotes ) : ''}
        ${recordedChecks( reviews, claim.id )}
        <h4>Source statement and assumptions</h4>
        <p>${rich( claim.statement )}</p>${richList( claim.assumptions )}<p>${rich( claim.scope )}</p>
        <p class="evidence-source">${escapeText( claim.locator )}<br>${sourceReference( claim )}</p>
    </details>`;
}

function indexEntry( item, selectedId, reviews ) {
    const selected = item.id === selectedId;
    const current = selected ? ' aria-current="true"' : '';
    return `<div class="evidence-index-item">
        <button type="button" data-evidence-item="${escapeText( item.id )}" aria-controls="reader-evidence-content"${current}>
            <span>${evidenceLabel( item )}</span><strong>${rich( item.claim.title )}</strong>
            <small>${item.evidence ? escapeText( item.evidence.status ) : item.kind === 'formal' ? 'Formalization pending' : item.kind === 'numerical' ? 'No reproduction recorded' : 'No evidence recorded'}</small>
        </button>
        ${selected ? reviewDisclosure( item.claim, reviews ) : ''}
    </div>`;
}

export function evidenceIndex( data, paper, selectedId ) {
    const items = evidenceItems( data, paper.id );
    const reviews = readingReviews( data, new Set( items.map( ( item ) => item.claim.id ) ) );
    return `<nav class="evidence-index" aria-label="Claim and evidence index">
        <h3>Claims and evidence</h3>
        <div class="evidence-index-list">${items.map( ( item ) => indexEntry( item, selectedId, reviews ) ).join( '' )}</div>
    </nav>`;
}

function versionDetails( claim ) {
    return `<details class="evidence-binding">
        <summary>Linked claim and version</summary>
        <p>${escapeText( claim.number || claim.claimKind || 'Result' )} · Claim version ${escapeText( claim.version )}</p>
        ${claim.sourceVersion ? `<p>${escapeText( claim.sourceVersion )}</p>` : ''}<p>${escapeText( claim.locator )}</p>
        ${sourceReference( claim )}
    </details>`;
}

export function recordDetails( { kind, evidence } ) {
    const { summary, status, scope, url, command, environment, artifactSha256 } = evidence;
    const formal = [];
    if ( evidence.kind === 'formal' || evidence.kind === 'counterexample' ) {
        if ( evidence.fidelity ) formal.push( 'Statement fidelity: ' + evidence.fidelity );
        if ( typeof evidence.noSorry === 'boolean' )
            formal.push( 'No admitted proofs confirmed: ' + ( evidence.noSorry ? 'yes' : 'no' ) );
        if ( Array.isArray( evidence.axioms ) )
            formal.push( 'Axioms: ' + ( evidence.axioms.join( ', ' ) || 'none listed' ) );
    }
    const heading =
        kind === 'counterexample' && status === 'passed'
            ? 'Verified counterexample'
            : recordLabels[ kind ] + ' · ' + escapeText( status );
    return `<h4>${heading}</h4>
        <p>${rich( summary )}</p><p>${rich( scope )}</p>
        ${kind === 'experiment' ? '<div class="evidence-experiment-slot"></div>' : ''}
        <details class="evidence-record">
            <summary>Evidence source and details</summary>
            ${evidenceLink( url, kind )}
            ${command ? `<pre>${escapeText( command )}</pre>` : ''}
            ${environment ? `<p>${escapeText( environment )}</p>` : ''}
            ${artifactSha256 ? `<p>${evidence.id === 'N5-counterexample@1' ? 'N5.lean (LF)' : 'Archived result'} SHA-256</p><code>${escapeText( artifactSha256 )}</code>` : ''}
            ${formal.length ? richList( formal ) : ''}
        </details>`;
}

export function evidenceResult( data, item ) {
    if ( !item ) return '<p class="evidence-empty">No claims recorded for this paper.</p>';
    const { claim } = item;
    let body = '<p>No evidence recorded for this claim version.</p>';
    if ( item.evidence ) body = recordDetails( item );
    else if ( item.kind === 'numerical' ) body = '<p>No reproduction recorded for this result.</p>';
    else if ( item.kind === 'formal' ) {
        const system = escapeText( data.scope.formalSystem );
        body = `<section class="formalization-empty" aria-label="${system} formalization details">
            <div class="formalization-heading"><h4>${system} formalization</h4><span class="evidence-status">Formalization pending</span></div>
            <div class="formalization-placeholder"><strong>${system} statement</strong><p>A ${system} statement and proof have yet to be recorded.</p></div>
        </section>`;
    }
    return `<article class="evidence-result" data-evidence-claim="${escapeText( claim.id )}">
        <header class="evidence-result-heading">
            <span class="result-number">${evidenceLabel( item )}</span><h3>${rich( claim.title )}</h3>
            <small>Claim version ${escapeText( claim.version )}</small>
        </header>
        ${body}
        ${versionDetails( claim )}
    </article>`;
}
