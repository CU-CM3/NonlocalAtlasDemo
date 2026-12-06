import {
    escapeText,
    rich,
    richList,
    orderedClaims,
    sourceReference,
    evidenceLink,
    isInteriorExperiment,
} from './reading.js';

const descriptions = {
    formal: 'Formalization pending',
    experiment: 'Reproducible interior-operator test',
    numerical: 'Numerical record available',
};

export function evidenceItems( data, paperId ) {
    const claims = orderedClaims( data, paperId );
    const versions = new Map( claims.map( ( claim ) => [ claim.id, claim ] ) );
    const items = [];
    const represented = new Set();
    for ( const evidence of data.evidence || [] ) {
        const claim = versions.get( evidence.claimId );
        if ( !claim || evidence.kind !== 'numerical' ) continue;
        items.push( {
            id: 'evidence:' + evidence.id,
            kind: isInteriorExperiment( evidence ) ? 'experiment' : 'numerical',
            claim,
            evidence,
        } );
        represented.add( claim.id );
    }
    for ( const claim of claims ) {
        if ( claim.extractionStatus === 'derived_example' && represented.has( claim.id ) ) continue;
        items.push( { id: 'formal:' + claim.id, kind: 'formal', claim } );
    }
    return items;
}

function evidenceLabel( { kind, claim } ) {
    if ( kind !== 'formal' ) return 'Numerical experiment';
    return escapeText( claim.number || claim.claimKind || 'Result' );
}

function recordedChecks( reviews, claimId ) {
    const records = reviews.filter( ( review ) => review.claimId === claimId );
    if ( !records.length ) return '';
    const summaries = records.map(
        ( review ) => `<p>
        <b>${escapeText( review.reviewer )}</b><br>${rich( review.notes )}
        <br><small>${rich( review.scope )}</small>
    </p>`,
    );
    return '<h4>Recorded checks</h4>' + summaries.join( '' );
}

function reviewDisclosure( claim, reviews ) {
    const questions = claim.reviewNotes?.length
        ? claim.reviewNotes
        : [ 'An independent review of the complete proof is pending.' ];
    return `<details class="evidence-check-notes">
        <summary>Review notes and assumptions</summary>
        <h4>Questions to check</h4>${richList( questions )}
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
            <small>${descriptions[ item.kind ]}</small>
        </button>
        ${selected ? reviewDisclosure( item.claim, reviews ) : ''}
    </div>`;
}

export function evidenceIndex( data, paper, selectedId ) {
    const items = evidenceItems( data, paper.id );
    return `<nav class="evidence-index" aria-label="Theorem and experiment index">
        <h3>Theorems and experiments</h3>
        <div class="evidence-index-list">${items.map( ( item ) => indexEntry( item, selectedId, data.reviews || [] ) ).join( '' )}</div>
    </nav>`;
}

function versionDetails( claim ) {
    return `<details class="evidence-binding">
        <summary>Linked claim and version</summary>
        <p><code>${escapeText( claim.id )}</code> · Claim version ${escapeText( claim.version )}</p>
        <p>${escapeText( claim.sourceVersion )}</p><p>${escapeText( claim.locator )}</p>
        ${sourceReference( claim )}
    </details>`;
}

function numericalDetails( { kind, evidence } ) {
    const { summary, scope, url, command, environment, artifactSha256 } = evidence;
    const preview =
        kind === 'experiment'
            ? '<div class="evidence-experiment-slot"></div>'
            : `<h4>Numerical record</h4><p>${rich( summary )}</p><p>${rich( scope )}</p>`;
    return `${preview}
        <details class="evidence-record">
            <summary>Archived results and reproduction steps</summary>
            <p>${rich( summary )}</p><p>${rich( scope )}</p>${evidenceLink( url )}
            ${command ? `<pre>${escapeText( command )}</pre>` : ''}
            ${environment ? `<p>${escapeText( environment )}</p>` : ''}
            ${artifactSha256 ? `<p>Archived result SHA-256</p><code>${escapeText( artifactSha256 )}</code>` : ''}
        </details>`;
}

const formalDetails = `<section class="formalization-empty" aria-label="Lean formalization details">
    <div class="formalization-heading"><h4>Lean formalization</h4><span class="evidence-status">Formalization pending</span></div>
    <div class="formalization-placeholder"><strong>Lean statement</strong><p>A Lean statement and proof have yet to be recorded.</p></div>
</section>`;

export function evidenceResult( data, item ) {
    if ( !item )
        return '<p class="evidence-empty">No claims or experiments are available for this paper.</p>';
    const { claim, kind } = item;
    return `<article class="evidence-result" data-evidence-claim="${escapeText( claim.id )}">
        <header class="evidence-result-heading">
            <span class="result-number">${evidenceLabel( item )}</span><h3>${rich( claim.title )}</h3>
            <small>Claim version ${escapeText( claim.version )}</small>
        </header>
        ${kind === 'formal' ? formalDetails : numericalDetails( item )}
        ${versionDetails( claim )}
    </article>`;
}
