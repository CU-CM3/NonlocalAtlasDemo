import { edgeLabels } from './graph-adapter.js';
import { rich, evidenceLink, escapeText as esc, externalLink } from './reading.js';

export const workflowLabels = {
    plan: 'Planned',
    in_progress: 'In progress',
    finished: 'Completed',
};
export const verdictLabels = {
    unreviewed: 'Unreviewed',
    in_review: 'Under review',
    supported: 'Supported by review',
    conditional: 'Supported under additional assumptions',
    refuted: 'Counterexample found',
    unresolved: 'Unresolved',
};

function section( title, content ) {
    return `<section><h3>${esc( title )}</h3>${content}</section>`;
}

function paragraphs( rows ) {
    return rows.map( ( text ) => `<p>${rich( text )}</p>` ).join( '' );
}

function jump( id, label = id ) {
    return `<button class="relation-link" data-select="${esc( id )}">${esc( label || id )}</button>`;
}

function actions( rows ) {
    return rows
        .map(
            ( row ) => `<button class="inline-item" data-select="${esc( row.id )}">
        <span>${rich( row.title )}</span><small>${esc( workflowLabels[ row.workflow ] || 'View' )} →</small>
    </button>`,
        )
        .join( '' );
}

function citationButtons( edges ) {
    return edges
        .map(
            ( edge ) => `<button class="edge-row" data-edge="${esc( edge.id )}">
        <span>${esc( edge.from )} → ${esc( edge.to )}</span><small>${esc( edge.locator )}</small>
    </button>`,
        )
        .join( '' );
}

function reviewDate( value ) {
    return new Date( value ).toLocaleDateString( 'en-US', { timeZone: 'America/New_York' } );
}

export function auditCards( records ) {
    return records
        .map( ( audit ) => {
            const primary = audit.method === 'primary_bibliography';
            const matched = audit.result === 'matched';
            return `<article class="audit-card">
            <div><strong>${primary ? 'Primary bibliography check' : 'Automated metadata check'}</strong>
                <span class="badge ${matched ? 'ok' : 'pending'}">${matched ? 'Matched' : 'Evidence pending'}</span></div>
            <p>${rich( audit.notes )}</p>
            <small>${esc( audit.reviewer )} · ${reviewDate( audit.checkedAt )}</small>
            <p>${externalLink( audit.source, audit.locator )}</p>
        </article>`;
        } )
        .join( '' );
}

function edgeInspector( { data, items, edge, tab } ) {
    const citation = edge.kind === 'cites';
    const from = items.get( edge.from );
    const to = items.get( edge.to );
    const endpoints = `${esc( edge.from )} → ${esc( edge.to )}`;
    const heading = citation
        ? `<div class="reader-heading"><span class="eyebrow">RELATION / CITATION</span>
            <h2>${endpoints}</h2><p>Citation direction and evidence</p>
            <span class="badge ok">Documented in the bibliography</span></div>`
        : `<div class="reader-heading"><h2>${esc( edgeLabels[ edge.kind ] )}</h2><p>${endpoints}</p></div>`;
    const linked = citation
        ? section(
              'Linked papers',
              `${jump( from.id, from.shortTitle )}<p>Citation</p>${jump( to.id, to.shortTitle )}`,
          )
        : section( 'Linked claims', `${jump( from.id, from.number )} → ${jump( to.id, to.number )}` );
    let details;
    if ( tab === 'review' ) {
        const audits = data.audits.filter(
            ( audit ) => audit.targetType === 'edge' && audit.targetId === edge.id,
        );
        details = citation
            ? section( 'Citation checks', auditCards( audits ) )
            : section(
                  'Review records',
                  auditCards( audits ) || '<p>No separate review is recorded for this link.</p>',
              );
    } else if ( tab === 'source' ) {
        details = citation
            ? section(
                  'Source location',
                  `<p>${esc( edge.locator )}</p>${externalLink( edge.source, 'Open primary source' )}<p>${rich( edge.rationale )}</p>`,
              )
            : section(
                  'Source',
                  `${rich( edge.rationale )}<p>${externalLink( edge.source, edge.locator )}</p>`,
              );
    } else if ( citation ) {
        details = section(
            'Proof dependency under review',
            '<p>The reference list confirms this citation. To establish a dependency, identify the result, where it is used, and which assumptions apply.</p><p class="muted">This citation has no linked Lean or numerical evidence.</p>',
        );
    } else {
        const records = data.evidence.filter( ( record ) => edge.evidenceIds.includes( record.id ) );
        const evidence = records
            .map( ( record ) => `<p>${rich( record.summary )}</p>${evidenceLink( record.url )}` )
            .join( '' );
        details = section( 'Linked evidence', evidence || '<p>No evidence record is linked.</p>' );
    }
    return { heading, content: linked + details };
}

function itemHeading( item, paper ) {
    const lastNames = paper.authors.map( ( name ) => name.split( ' ' ).pop() ).join( ' · ' );
    const badge = {
        task: 'Task',
        claim: verdictLabels[ item.verdict ],
        paper: 'Included · mathematical claims await review',
    }[ item.kind ];
    return `<div class="reader-heading">
        <span class="eyebrow">${paper.tier === 'core' ? 'CORE' : 'RELATED'} / ${esc( item.id )}</span>
        <h2>${rich( item.shortTitle || item.title )}</h2>
        <p class="subtitle">${esc( lastNames )} / ${esc( paper.year )}</p>
        <span class="badge">${esc( badge )}</span>
    </div>`;
}

function paperSource( paper, claims ) {
    const countDate = paper.citationCheckedAt ? reviewDate( paper.citationCheckedAt ) : 'Unavailable';
    const impact =
        paper.impactNote ||
        'Related papers were selected for topical relevance and traceable citations. Citation counts measure bibliographic activity only.';
    const guide = ( paper.readingGuide || [] ).map( ( entry ) => `<li>${rich( entry )}</li>` ).join( '' );
    return [
        section(
            'Original paper',
            `<p class="paper-title">${esc( paper.title )}</p>
            <p class="authors">${esc( paper.authors.join( ', ' ) )}</p><p class="doi">${externalLink( paper.url, paper.doi )}</p>`,
        ),
        section(
            'Selected version',
            `<p>${esc( paper.versionLabel || paper.versionYear )}</p>
            ${externalLink( paper.versionUrl || paper.source, 'Open review source' )}
            <p class="muted">Published ${esc( paper.year )} · version used ${esc( paper.versionYear )}</p>`,
        ),
        section(
            'Overview',
            `<p>${rich( paper.summary )}</p><p><strong>${rich( paper.role || paper.cluster )}</strong></p>`,
        ),
        section(
            'Citation data',
            `<div class="impact-number">${esc( paper.citationCount ?? '—' )}<span>Crossref citations</span></div>
            <p class="muted">${countDate}. This is the cumulative count at the time of retrieval.</p>
            ${paper.citationSource ? externalLink( paper.citationSource, 'View count source' ) : ''}<p>${esc( impact )}</p>`,
        ),
        section(
            'Read more',
            `<p>${rich( paper.demoQuestion || '' )}</p><ul>${guide}</ul>
            <button id="expand-neighbors">Show this paper’s network</button> <button id="enter-paper">Explore claims and tasks</button>`,
        ),
        paper.catalogueNotes?.length
            ? section( 'Version and bibliographic notes', paragraphs( paper.catalogueNotes ) )
            : '',
        section(
            'Claims',
            actions( claims ) ||
                '<p class="muted">The full theorem and its assumptions still need to be extracted. Bibliographic checks establish the identity of the paper.</p>',
        ),
    ].join( '' );
}

function sourceDetails( item, paper, claims ) {
    if ( item.kind === 'task' ) {
        return section(
            'Task and completion criteria',
            `<p>${rich( item.goal )}</p>
            <p>Record the full statement, assumptions, source location, and version before checking the proof.</p>
            ${jump( paper.id, 'Back to paper' )}`,
        );
    }
    if ( item.kind === 'claim' ) {
        const assumptions = item.assumptions.map( ( text ) => `<li>${rich( text )}</li>` ).join( '' );
        return (
            section( 'Full statement', `<p>${rich( item.statement )}</p>` ) +
            section( 'Assumptions', `<ol>${assumptions}</ol>` ) +
            section( 'Source location', `<p>${esc( item.locator )}</p>` )
        );
    }
    return paperSource( paper, claims );
}

function reviewsForPaper( data, paper, claims, edges ) {
    const claimIds = new Set( claims.map( ( claim ) => claim.id ) );
    const notes = data.reviews
        .filter( ( review ) => claimIds.has( review.claimId ) )
        .map( ( review ) => review.notes );
    const audits = data.audits.filter(
        ( audit ) => audit.targetType === 'paper' && audit.targetId === paper.id,
    );
    return [
        section(
            'Completed bibliographic and citation checks',
            '<p>Each check records its source. Bibliographic checks and DOI matches confirm the identity of a citation.</p>',
        ),
        auditCards( audits ),
        section(
            'Citations involving this paper',
            citationButtons( edges ) || '<p>No confirmed connections yet.</p>',
        ),
        section(
            'Mathematical reviews',
            paragraphs( notes ) ||
                '<p>Review is pending for the statements, assumptions, proofs, and possible counterexamples.</p>',
        ),
    ].join( '' );
}

function evidenceForItem( data, item, paper, claims ) {
    const claimIds = new Set( item.kind === 'claim' ? [ item.id ] : claims.map( ( claim ) => claim.id ) );
    const records = data.evidence.filter( ( record ) => claimIds.has( record.claimId ) );
    const cards = records
        .map(
            ( record ) => `<article>
        <h4>${esc( record.claimId )}</h4><p>${rich( record.summary )}</p><p>${rich( record.scope )}</p>${evidenceLink( record.url )}
    </article>`,
        )
        .join( '' );
    return [
        section(
            'Lean and numerical evidence',
            cards || '<p>No corresponding Lean or numerical evidence is available.</p>',
        ),
        section( 'Next steps', actions( data.tasks.filter( ( task ) => task.paperId === paper.id ) ) ),
        section(
            'Reproducing the evidence',
            '<ul><li>Exact claim and version</li><li>Assumptions and scope</li><li>Code, command, environment, and results</li><li>For Lean, check the formal statement against the source and inspect admitted proofs and extra axioms.</li></ul>',
        ),
    ].join( '' );
}

export function itemInspector( { data, items, selected, edgeId, tab } ) {
    const edge = data.edges.find( ( record ) => record.id === edgeId );
    if ( edge ) return edgeInspector( { data, items, edge, tab } );
    const item = items.get( selected );
    const paper = item.kind === 'paper' ? item : items.get( item.paperId );
    const claims = data.claims.filter( ( claim ) => claim.paperId === paper.id );
    const edges = data.edges.filter( ( record ) => record.from === paper.id || record.to === paper.id );
    let content;
    if ( tab === 'source' ) {
        content = sourceDetails( item, paper, claims );
        if ( edges.length ) content += section( 'Checked citations', citationButtons( edges ) );
    } else if ( tab === 'review' ) {
        content = reviewsForPaper( data, paper, claims, edges );
    } else {
        content = evidenceForItem( data, item, paper, claims );
    }
    return { heading: itemHeading( item, paper ), content };
}
