import { texToMathML } from './vendor/mathjax/tex-mml.mjs';
import { paperText } from './paper-relations.js';
import { archiveHref, interiorUrl, studyUrl } from './numerical.js';

const entities = { '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' };
export function escapeText( value ) {
    return String( value ?? '' ).replace( /[&<>"']/g, ( character ) => entities[ character ] );
}

// Option text, tooltips and accessible names cannot contain MathML.
// Keep unfamiliar expressions intact and leave the source title alone.
const compactMath = new Map( [
    [ 'L^2', 'L²' ],
    [ 'H^1', 'H¹' ],
    [ 'H^{-1}', 'H⁻¹' ],
    [ '\\delta^2', 'δ²' ],
    [ 'd_j=-d_j^*', 'dⱼ = −dⱼ*' ],
] );
export function textTitle( title ) {
    return title?.replace( /\\\((.*?)\\\)/g, ( source, tex ) => compactMath.get( tex ) ?? source );
}

function updateFormulaFocus( entries ) {
    for ( const { target } of entries ) {
        const canScroll = target.clientWidth > 0 && target.scrollWidth > target.clientWidth;
        if ( canScroll && !target.closest( 'button, a, summary' ) ) target.tabIndex = 0;
        else target.removeAttribute( 'tabindex' );
    }
}

// A formula becomes a keyboard stop only when the available width requires scrolling.
if ( globalThis.customElements && !customElements.get( 'atlas-formula' ) ) {
    const observer = new ResizeObserver( updateFormulaFocus );
    customElements.define(
        'atlas-formula',
        class extends HTMLElement {
            connectedCallback() {
                observer.observe( this );
            }
            disconnectedCallback() {
                observer.unobserve( this );
            }
        },
    );
}

const renderedFormulas = new Map();
// MathJax already uses a styled Unicode glyph for these symbols. Remove
// the duplicate, deprecated variant only for those single-glyph tokens.
// Keep mathvariant="normal" on upright variables and operators.
const encodedVariant =
    / mathvariant="(?:script|double-struck|bold|sans-serif)"(?=[^<>]*>&#x(?:1D[4-7]|21)[\dA-F]{2};<\/m[in]>)/g;
// Mark TeX accents explicitly for MathML readers. A generic overscript
// (for example, a condition above an equals sign) is not an accent.
const accentGroup =
    /(<mrow [^>]*data-latex="\\(?:widehat|widetilde|hat|tilde|bar|vec)\b[^"]*">\s*<mover)>/g;
const overline = /<mover(?= data-latex="\\overline\b)/g;
const mathDelimiters = /\$\$([\s\S]*?)\$\$|\\\[([\s\S]*?)\\\]|\\\(([\s\S]*?)\\\)|\$([^$\n]+)\$/g;

function renderFormula( [ source, dollars, brackets, parentheses, inline ] ) {
    if ( renderedFormulas.has( source ) ) return renderedFormulas.get( source );

    const tex = dollars ?? brackets ?? parentheses ?? inline;
    const display = dollars !== undefined || brackets !== undefined;
    let markup;
    try {
        const math = texToMathML( tex, display )
            .replace( encodedVariant, '' )
            .replace( accentGroup, '$1 accent="true">' )
            .replace( overline, '<mover accent="true"' )
            // The overline and the ordinary arrow carry legacy operator attributes.
            .replaceAll( '<mo accent="true">&#x2015;</mo>', '<mo>&#x2015;</mo>' )
            .replace( /<mo accent="false" (?=[^>]*data-latex="\\to")/g, '<mo ' );
        markup = `<atlas-formula class="math-${display ? 'display' : 'inline'}">${math}</atlas-formula>`;
    } catch {
        markup = `<code class="formula-fallback">${escapeText( tex )}</code>`;
    }
    renderedFormulas.set( source, markup );
    return markup;
}

export function rich( value ) {
    const text = String( value ?? '' );
    const prose = ( segment ) => escapeText( segment ).replaceAll( '\n', '<br>' );
    const fragments = [];
    let start = 0;
    for ( const match of text.matchAll( mathDelimiters ) ) {
        fragments.push( prose( text.slice( start, match.index ) ) );
        start = match.index + match[ 0 ].length;
        let formula = renderFormula( match );
        // Keep sentence punctuation beside a display equation. Preserve the
        // source TeX and the cached formula when other passages use it again.
        if (
            ( match[ 1 ] !== undefined || match[ 2 ] !== undefined ) &&
            /[.,;:!?]/.test( text[ start ] ) &&
            ( start + 1 === text.length || /\s/.test( text[ start + 1 ] ) ) &&
            formula.includes( '</math>' )
        ) {
            formula = formula.replace( '</math>', '<mtext>' + text[ start ] + '</mtext></math>' );
            start++;
        }
        fragments.push( formula );
    }
    fragments.push( prose( text.slice( start ) ) );
    return fragments.join( '' );
}

export function richList( items = [] ) {
    return `<ul>${items.map( ( item ) => `<li>${rich( item )}</li>` ).join( '' )}</ul>`;
}

export function safeExternalUrl( value ) {
    try {
        const url = new URL( value );
        return url.protocol === 'https:' && !url.username && !url.password ? url.href : '';
    } catch {
        return '';
    }
}

export function externalLink( url, label, accessibleLabel = '' ) {
    const href = safeExternalUrl( url );
    if ( !href ) return '';
    const name = accessibleLabel ? ` aria-label="${escapeText( accessibleLabel )}"` : '';
    return `<a href="${escapeText( href )}" target="_blank" rel="noopener"${name}>${escapeText( label )}</a>`;
}

export function sourceReference( claim ) {
    if ( claim.extractionStatus === 'source_excerpt' )
        return externalLink( claim.sourceUrl, 'Open publisher page' );
    // Keep the edition URL common to all claims for cross-references within a paper.
    const page = claim.locator?.match( /\bPDF pp?\. (\d+)/ )?.[ 1 ];
    const url =
        page && claim.sourceUrl && !claim.sourceUrl.includes( '#' )
            ? claim.sourceUrl + '#page=' + page
            : claim.sourceUrl;
    return externalLink( url, 'Open original paper' );
}

export function isInteriorExperiment( evidence ) {
    return evidence.kind === 'numerical' && evidence.widget === 'interior-midpoint';
}

export function evidenceLink( url, kind ) {
    if ( url === studyUrl || url === interiorUrl ) {
        const href = archiveHref( url );
        if ( !href ) return '';
        const title =
            url === studyUrl ? 'Numerical results and code (JSON)' : 'Experiment results (JSON)';
        const file = url === studyUrl ? 'replications.json' : 'experiment.json';
        return '<a href="' + escapeText( href ) + '" download="' + file + '">' + title + '</a>';
    }
    return externalLink( url, kind === 'counterexample' ? 'Source paper' : 'Code and records' );
}

const status = {
    full_text_statement: 'Statement from full text',
    repaired_statement: 'Atlas revision · see changes and assumptions',
    source_excerpt: 'Publisher section excerpt',
    abstract_contribution: 'Contribution from abstract',
    derived_example: 'Atlas example',
    source_extracted: 'Statement from full text',
};

function claimNumber( claim ) {
    return escapeText( claim.number || claim.claimKind || 'Result' );
}

export function sourceStatus( claim ) {
    return escapeText( status[ claim.extractionStatus ] || claim.extractionStatus || 'Source result' );
}

function claimHeading( claim ) {
    const label = [ 'abstract_contribution', 'source_excerpt', 'derived_example' ].includes(
        claim.extractionStatus,
    )
        ? 'abstract-label'
        : '';
    return `<span class="result-number">${claimNumber( claim )}</span>
    <strong>${rich( claim.title )}</strong>
    <small class="${label}">${sourceStatus( claim )}</small>`;
}

function claimBody( claim, inlineReview ) {
    const review = inlineReview
        ? `<details class="claim-check"><summary>Review notes and open questions</summary>
            <p>${claim.extractionStatus === 'derived_example' ? 'The numerical check covers only the atlas example.' : claim.verdict === 'unreviewed' ? 'The atlas has no final verdict for this result.' : 'Claim verdict: ' + escapeText( claim.verdict.replaceAll( '_', ' ' ) ) + '.'}</p>
            ${claim.reviewNotes?.length ? richList( claim.reviewNotes ) : ''}
        </details>`
        : `<button type="button" data-result-review="${escapeText( claim.id )}">View review and evidence</button>`;
    const notation = claim.notation?.length
        ? `<details><summary>Notation</summary>${richList( claim.notation )}</details>`
        : '';
    return `<div class="theorem-body">
        <div class="source-location">
            <span>${escapeText( claim.locator )}</span>
            ${sourceReference( claim )}
            ${claim.sourceVersion ? `<details><summary>Version used</summary><small>${escapeText( claim.sourceVersion )}</small></details>` : ''}
        </div>
        ${claim.importance ? `<p class="why">${rich( claim.importance )}</p>` : ''}
        <h4>Statement</h4>
        <p>${rich( claim.statement )}</p>
        <h4>Assumptions and scope</h4>
        ${richList( claim.assumptions )}
        <p class="scope-limit">${rich( claim.scope )}</p>
        ${notation}
        ${review}
    </div>`;
}

export function claimCard( claim, open = false, prefix = '', { inlineReview = false } = {} ) {
    return `<details class="theorem-card" id="${escapeText( prefix )}result-${escapeText( claim.id )}"${open ? ' open' : ''}>
        <summary>${claimHeading( claim )}</summary>
        ${claimBody( claim, inlineReview )}
    </details>`;
}

export function orderedClaims( data, paperId ) {
    const papers = new Map( ( data.papers || [] ).map( ( paper ) => [ paper.id, paper ] ) );
    return data.claims
        .filter( ( claim ) => claim.paperId === paperId )
        .map( ( claim ) => ( {
            ...claim,
            importance: paperText( claim.importance, papers ),
            statement: paperText( claim.statement, papers ),
            scope: paperText( claim.scope, papers ),
            notation: claim.notation?.map( ( note ) => paperText( note, papers ) ),
            reviewNotes: claim.reviewNotes?.map( ( note ) => paperText( note, papers ) ),
        } ) )
        .sort( ( a, b ) => ( b.priority === 'core' ) - ( a.priority === 'core' ) );
}

// Version 0.1 used the result type to choose a matrix.
export function claimSection( claim ) {
    return (
        claim.section ?? ( [ 'numerical', 'demo' ].includes( claim.claimKind ) ? 'numerical' : 'theory' )
    );
}

export function sourceResult( claim, prefix = '' ) {
    return `<article class="source-result" id="${escapeText( prefix )}reader-focus-result-${escapeText( claim.id )}">
        <header class="source-result-heading">
            <span class="result-number">${claimNumber( claim )}</span>
            <h3>${rich( claim.title )}</h3>
            <small>${sourceStatus( claim )}</small>
        </header>
        ${claimBody( claim, true )}
    </article>`;
}

export function sourceIndex( data, paper, selectedId ) {
    const buttons = orderedClaims( data, paper.id ).map( ( claim ) => {
        const current = claim.id === selectedId ? ' aria-current="true"' : '';
        return `<button type="button" data-source-claim="${escapeText( claim.id )}" aria-controls="reader-source-content"${current}>
            <span>${claimNumber( claim )}</span><strong>${rich( claim.title )}</strong>
        </button>`;
    } );
    return `<nav class="source-index" aria-label="Theorem and result index">
        <h3>Theorems and results</h3>
        <div class="source-index-list">${buttons.join( '' )}</div>
    </nav>`;
}

export const readingLayerNames = [ 'Paper overview', 'Source results', 'Review and evidence' ];

function paperLinks( paper ) {
    return `<div class="deck-links">
        ${externalLink( paper.url, 'DOI' )} ${externalLink( paper.versionUrl || paper.source, 'Selected version' )}
    </div><p class="deck-version">${escapeText( paper.versionLabel || paper.versionYear )}</p>`;
}

function countLabel( count, noun ) {
    return `${count} ${noun}${count === 1 ? '' : 's'}`;
}

function paperOverview( paper, claims ) {
    const counts = [ countLabel( claims.length, 'record' ) ];
    if ( paper.theoremIndex?.length ) counts.push( countLabel( paper.theoremIndex.length, 'theorem' ) );
    return `<div class="deck-cover">
        <h2>${escapeText( paper.shortTitle )}</h2><p>${rich( paper.summary )}</p>
        <span class="deck-count">${counts.join( ' · ' )}</span>
        ${paper.priorities?.length ? '<h3>Why read this paper?</h3>' + richList( paper.priorities ) : ''}
        ${paperLinks( paper )}
    </div>`;
}

function paperSources( paper, claims, prefix ) {
    const citations = Number.isInteger( paper.citationCount )
        ? `Cumulative Crossref citations at retrieval: ${paper.citationCount}.`
        : 'Crossref citation count unavailable.';
    const note =
        paper.extractionNote ||
        'Extraction status reflects the available source. Proof review is recorded separately.';
    return `<details class="paper-reference">
        <summary>Paper, version, and source links</summary>
        <p>${escapeText( paper.title )}</p><p>${escapeText( paper.authors.join( ' · ' ) )}</p>
        ${paperLinks( paper )}<p>${citations}</p>
    </details>
    <p class="deck-intro">${rich( note )}</p>
    ${paper.priorities?.length ? `<details class="reading-priorities"><summary>Suggested starting points</summary>${richList( paper.priorities )}</details>` : ''}
    ${claims.map( ( claim ) => claimCard( claim, false, prefix, { inlineReview: true } ) ).join( '' ) || '<p>No source results recorded for this paper.</p>'}`;
}

function evidenceSummary( evidence ) {
    const command = evidence.command ? `<pre>${escapeText( evidence.command )}</pre>` : '';
    const environment = evidence.environment
        ? `<small>${escapeText( evidence.environment )}</small>`
        : '';
    const hash = evidence.artifactSha256
        ? `<details><summary>Result SHA-256</summary><code>${escapeText( evidence.artifactSha256 )}</code></details>`
        : '';
    return `<div class="deck-evidence">
        <small>${escapeText( evidence.kind )} · ${escapeText( evidence.status )}</small>
        <b>${escapeText( evidence.summary )}</b><p>${rich( evidence.scope )}</p>
        ${evidenceLink( evidence.url, evidence.kind )}${command}${environment}${hash}
    </div>`;
}

const assessmentLabels = {
    pass: 'Possibly correct',
    fail: 'Concern',
    inconclusive: 'Inconclusive',
};

export function reviewOutcome( review ) {
    return review.purpose === 'correctness' ? assessmentLabels[ review.result ] : review.result;
}

export function reviewSupport( review ) {
    const link =
        review.sourceUrl && externalLink( review.sourceUrl, 'Additional source for this check' );
    const independent = review.independentResult
        ? `<h4>Independent result under additional assumptions</h4><p>${rich( review.independentResult )}</p>`
        : '';
    const steps = review.calculation?.map( ( step ) => `<p>${rich( step )}</p>` ).join( '' );
    return (
        ( link ? `<p>${link}</p>` : '' ) +
        independent +
        ( steps ? `<details><summary>Supporting calculation</summary>${steps}</details>` : '' )
    );
}

// Text-only readers have no separate correction panel.
export function reviewDetails( review ) {
    const support = reviewSupport( review );
    const fix = review.correction;
    if ( !fix ) return support;
    return (
        support +
        `<details><summary>Proposed atlas correction</summary>
        <p>${rich( fix.statement )}</p>
        <h4>Revised assumptions</h4>${richList( fix.assumptions )}
        <h4>Reasoning</h4><p>${rich( fix.reasoning )}</p>
        <h4>AI check of the revision</h4><p>${rich( fix.check )}</p>
        <small>${escapeText( fix.locator )}</small>
    </details>`
    );
}

export function readingReviews( data, claimIds ) {
    const papers = new Map( ( data.papers || [] ).map( ( paper ) => [ paper.id, paper ] ) );
    const corrections = new Map(
        ( data.corrections || [] )
            .filter( ( fix ) => fix.visibility === 'public' && fix.result === 'pass' )
            .map( ( fix ) => [ fix.reviewId, fix ] ),
    );
    return ( data.reviews || [] )
        .filter( ( review ) => claimIds.has( review.claimId ) )
        .map( ( review ) => ( {
            ...review,
            notes: paperText( review.notes, papers ),
            correction: corrections.get( review.id ),
        } ) );
}

function paperEvidence( claims, data ) {
    const byId = new Map( claims.map( ( claim ) => [ claim.id, claim ] ) );
    const evidence = data.evidence.filter( ( item ) => byId.has( item.claimId ) );
    const reviews = readingReviews( data, byId );
    return `<h3>Available evidence</h3>
        ${evidence.map( evidenceSummary ).join( '' ) || '<p>No evidence recorded for this paper.</p>'}
        ${evidence.some( isInteriorExperiment ) ? '<div class="experiment"></div>' : ''}
        <h3>Recorded reviews</h3>
        ${
            reviews
                .map(
                    ( review ) =>
                        `<details><summary>${claimNumber( byId.get( review.claimId ) )} · ${escapeText( reviewOutcome( review ) )}</summary>
                <p>${escapeText( review.reviewer )}</p><p>${rich( review.notes )}</p><p>${rich( review.scope )}</p>
                ${reviewDetails( review )}
            </details>`,
                )
                .join( '' ) || '<p>No reviews recorded for this paper.</p>'
        }
        ${claims.length ? '<h3>Specific review targets</h3>' + richList( claims.slice( 0, 4 ).map( ( c ) => ( c.number || c.title ) + ': ' + c.scope ) ) : ''}`;
}

function deckNavigation( paper, layer ) {
    if ( layer === 0 ) return '<span>1 / 3 · Paper overview</span>';
    const id = escapeText( paper.id );
    return `<button type="button" data-deck-prev="${id}">Previous view</button>
        <span><b>${layer + 1} / 3</b> ${readingLayerNames[ layer ]}</span>
        <button type="button" data-deck-next="${id}"${layer === 2 ? ' disabled' : ''}>Next view</button>`;
}

export function deckCard( data, paper, layer = 0, options = {} ) {
    const claims = orderedClaims( data, paper.id );
    let body = '';
    switch ( layer ) {
        case 0:
            body = paperOverview( paper, claims );
            break;
        case 1:
            body = paperSources( paper, claims, options.prefix );
            break;
        case 2:
            body = paperEvidence( claims, data );
            break;
    }

    const title = escapeText( paper.shortTitle );
    if ( options.readingWindow ) {
        return `<div class="deck-body" tabindex="0" aria-label="${title} · ${readingLayerNames[ layer ]}">${body}</div>`;
    }
    return `<header class="deck-header">
        <span><b>${escapeText( paper.year )}</b>${layer ? ' ' + title : ''}</span>
        <small>${paper.tier === 'core' ? 'Core' : 'Related'}</small>
    </header>
    <div class="deck-body ${layer === 0 ? 'cover-body' : ''}" tabindex="-1" aria-label="${title} content">${body}</div>
    <footer class="deck-footer">${deckNavigation( paper, layer )}</footer>`;
}

export function deckPage( data, layers = {}, query = '', showSecondary = true ) {
    const term = query.trim().toLowerCase();
    const matches = data.papers.filter( ( paper ) =>
        [ paper.id, paper.title, paper.shortTitle, paper.doi, ...paper.authors ]
            .join( ' ' )
            .toLowerCase()
            .includes( term ),
    );
    const related = matches.filter( ( paper ) => paper.tier === 'secondary' );
    const core = matches.filter( ( paper ) => paper.tier === 'core' );
    const count = showSecondary ? matches.length : core.length;
    let message = `Found ${countLabel( count, 'paper' )}`;
    if ( !count )
        message =
            related.length && !showSecondary
                ? 'No papers match this scope. Open Help to include related papers.'
                : 'No papers found. Try a title, author, or DOI.';

    const grid = ( papers ) =>
        `<div class="deck-grid">${papers
            .map(
                ( paper ) =>
                    `<article class="paper-deck" id="deck-${escapeText( paper.id )}">${deckCard( data, paper, layers[ paper.id ] || 0 )}</article>`,
            )
            .join( '' )}</div>`;
    return `<div class="deck-introduction">
        <div><h1>${escapeText( data.title )}</h1>
        <p>Select a paper to see source statements, assumptions, and evidence.</p></div>
        <label><span class="sr-only">Find a paper</span><input id="deck-search" type="search" value="${escapeText( query )}" placeholder="Search by paper or author"></label>
    </div>
    ${term ? `<p class="search-result-status" role="status">${message}</p>` : ''}
    <div class="deck-section-title"><h2>Core papers (${core.length})</h2></div>
    ${grid( core )}
    ${showSecondary ? `<div class="deck-section-title" id="secondary-section"><h2>Closely related papers</h2></div>${grid( related )}` : ''}
    <p class="deck-endnote">Connections are documented in the sources. Citation counts are cumulative and measure bibliographic activity.</p>`;
}
