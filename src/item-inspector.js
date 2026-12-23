import { edgeLabels } from './graph-adapter.js';
import { contributions, confidenceLabels } from './contributions.js';
import { paperText } from './paper-relations.js';
import {
    rich,
    evidenceLink,
    escapeText as esc,
    externalLink,
    reviewOutcome,
    readingReviews,
    reviewDetails,
} from './reading.js';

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

function paragraphs( rows, papers ) {
    return rows.map( ( text ) => `<p>${rich( paperText( text, papers ) )}</p>` ).join( '' );
}

function jump( id, label ) {
    return `<button class="relation-link" data-select="${esc( id )}">${esc( label )}</button>`;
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

export function edgeTitle( edge, items ) {
    const label = ( id ) => {
        const item = items.get( id );
        return item.shortTitle
            ? `${item.mapLabel || item.shortTitle} (${item.year})`
            : item.number || item.title;
    };
    return `${label( edge.from )} → ${label( edge.to )}`;
}

function citationButtons( edges, papers ) {
    return edges
        .map(
            ( edge ) => `<button class="edge-row" data-edge="${esc( edge.id )}">
        <span>${esc( edgeTitle( edge, papers ) )}</span><small>${esc( edge.locator )}</small>
    </button>`,
        )
        .join( '' );
}

function reviewDate( value ) {
    return new Date( value ).toLocaleDateString( 'en-US', { timeZone: 'America/New_York' } );
}

export function auditCards( records, papers ) {
    return records
        .map( ( audit ) => {
            const primary = audit.method === 'primary_bibliography';
            const matched = audit.result === 'matched';
            return `<article class="audit-card">
            <div><strong>${primary ? 'Primary bibliography check' : 'Automated metadata check'}</strong>
                <span class="badge ${matched ? 'ok' : 'pending'}">${matched ? 'Matched' : 'Unresolved'}</span></div>
            <p>${rich( paperText( audit.notes, papers ) )}</p>
            <small>${esc( audit.reviewer )} · ${reviewDate( audit.checkedAt )}</small>
            <p>${externalLink( audit.source, audit.locator )}</p>
        </article>`;
        } )
        .join( '' );
}

function edgeInspector( { data, items, papers, edge, tab } ) {
    const citation = edge.kind === 'cites';
    const from = items.get( edge.from );
    const to = items.get( edge.to );
    const endpoints = esc( edgeTitle( edge, items ) );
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
        : section(
              'Linked claims',
              `${jump( from.id, from.number || from.title )} → ${jump( to.id, to.number || to.title )}`,
          );
    let details;
    if ( tab === 'review' ) {
        const audits = data.audits.filter(
            ( audit ) => audit.targetType === 'edge' && audit.targetId === edge.id,
        );
        details = section(
            citation ? 'Citation checks' : 'Review records',
            auditCards( audits, papers ) || '<p>No audit recorded for this link.</p>',
        );
    } else if ( tab === 'source' ) {
        const rationale = rich( paperText( edge.rationale, papers ) );
        details = citation
            ? section(
                  'Source location',
                  `<p>${esc( edge.locator )}</p>${externalLink( edge.source, 'Open primary source' )}<p>${rationale}</p>`,
              )
            : section( 'Source', `${rationale}<p>${externalLink( edge.source, edge.locator )}</p>` );
    } else {
        const records = data.evidence.filter( ( record ) => edge.evidenceIds.includes( record.id ) );
        const evidence = records
            .map(
                ( record ) =>
                    `<p>${rich( record.summary )}</p>${evidenceLink( record.url, record.kind )}`,
            )
            .join( '' );
        details = section( 'Linked evidence', evidence || '<p>No evidence record is linked.</p>' );
        if ( citation ) details += '<p>A citation alone does not establish a proof dependency.</p>';
    }
    return { heading, content: linked + details };
}

export function mapResultIndex( data ) {
    const byClaim = new Map();
    for ( const paper of data.papers ) {
        const { theory, numerical } = contributions( data, paper.id );
        for ( const row of [ ...theory, ...numerical ] ) {
            const id = row.claim.id;
            if ( !byClaim.has( id ) ) byClaim.set( id, [] );
            byClaim.get( id ).push( row );
        }
    }
    return byClaim;
}

export function mapVerdict( item, results ) {
    const rows = results?.get( item.id );
    if ( !rows?.length ) return verdictLabels[ item.verdict ];
    if ( rows.length === 1 ) return confidenceLabels[ rows[ 0 ].status ];
    return rows.map( ( r ) => r.code + ' · ' + confidenceLabels[ r.status ] ).join( ' / ' );
}

function itemHeading( item, paper, results ) {
    const lastNames = paper.authors.map( ( name ) => name.split( ' ' ).pop() ).join( ' · ' );
    const badge = {
        task: 'Task',
        claim: mapVerdict( item, results ),
        paper: paper.status === 'selected' ? 'Selected paper' : 'Candidate paper',
    }[ item.kind ];
    return `<div class="reader-heading">
        <span class="eyebrow">${paper.tier === 'core' ? 'CORE' : 'RELATED'} / ${esc( item.number || item.kind )}</span>
        <h2>${rich( item.shortTitle || item.title )}</h2>
        <p class="subtitle">${esc( lastNames )} / ${esc( paper.year )}</p>
        <span class="badge">${esc( badge )}</span>
    </div>`;
}

function paperSource( paper, claims, papers ) {
    const countDate = paper.citationCheckedAt ? reviewDate( paper.citationCheckedAt ) : 'Unavailable';

    const guide = ( paper.readingGuide || [] )
        .map( ( entry ) => `<li>${rich( paperText( entry, papers ) )}</li>` )
        .join( '' );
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
            `<p>${rich( paper.summary )}</p><p><strong>${rich( paperText( paper.role || paper.cluster, papers ) )}</strong></p>`,
        ),
        section(
            'Citation data',
            `<div class="impact-number">${esc( paper.citationCount ?? '—' )}<span>Crossref citations</span></div>
            <p class="muted">${countDate}. This is the cumulative count at the time of retrieval.</p>
            ${paper.citationSource ? externalLink( paper.citationSource, 'View count source' ) : ''}${paper.impactNote ? `<p>${rich( paper.impactNote )}</p>` : ''}`,
        ),
        section(
            'Read more',
            `<p>${rich( paper.demoQuestion || '' )}</p><ul>${guide}</ul>
            <button id="expand-neighbors">Show this paper’s network</button> <button id="enter-paper">Explore claims and tasks</button>`,
        ),
        paper.catalogueNotes?.length
            ? section( 'Version and bibliographic notes', paragraphs( paper.catalogueNotes, papers ) )
            : '',
        section(
            'Claims',
            actions( claims ) || '<p class="muted">No claims recorded for this paper.</p>',
        ),
    ].join( '' );
}

function sourceDetails( item, paper, claims, papers ) {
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
            section( 'Full statement', `<p>${rich( paperText( item.statement, papers ) )}</p>` ) +
            section( 'Assumptions', `<ol>${assumptions}</ol>` ) +
            section( 'Source location', `<p>${esc( item.locator )}</p>` )
        );
    }
    return paperSource( paper, claims, papers );
}

function reviewsForPaper( data, paper, claims, edges, papers ) {
    const byId = new Map( claims.map( ( claim ) => [ claim.id, claim ] ) );
    const notes = readingReviews( data, byId )
        .map( ( review ) => {
            const claim = byId.get( review.claimId );
            const summary =
                [
                    paperText( claim.number || claim.title, papers ),
                    review.reviewer,
                    reviewOutcome( review ),
                ].join( ' · ' ) +
                '\n' +
                review.notes +
                ( review.purpose === 'correctness' ? '\n' + review.scope : '' );
            return `<p>${rich( summary )}</p>` + reviewDetails( review );
        } )
        .join( '' );
    const audits = data.audits.filter(
        ( audit ) => audit.targetType === 'paper' && audit.targetId === paper.id,
    );
    return [
        section(
            'Bibliographic checks',
            auditCards( audits, papers ) || '<p>No checks recorded for this paper.</p>',
        ),
        section(
            'Citations involving this paper',
            citationButtons( edges, papers ) || '<p>No citations recorded for this paper.</p>',
        ),
        section( 'Mathematical reviews', notes || '<p>No mathematical reviews recorded.</p>' ),
    ].join( '' );
}

function evidenceForItem( data, item, paper, claims ) {
    const claimIds = new Set( item.kind === 'claim' ? [ item.id ] : claims.map( ( claim ) => claim.id ) );
    const records = data.evidence.filter( ( record ) => claimIds.has( record.claimId ) );
    const cards = records
        .map(
            ( record ) => `<article>
        <h4>${esc( claims.find( ( claim ) => claim.id === record.claimId )?.number || 'Result' )}</h4><small>${esc( record.kind )} · ${esc( record.status )}</small><p>${rich( record.summary )}</p><p>${rich( record.scope )}</p>${evidenceLink( record.url, record.kind )}
    </article>`,
        )
        .join( '' );
    return [
        cards ? section( 'Evidence records', cards ) : '',
        section( 'Next steps', actions( data.tasks.filter( ( task ) => task.paperId === paper.id ) ) ),
        section(
            'Reproducing the evidence',
            '<ul><li>Exact claim and version</li><li>Assumptions and scope</li><li>Code, command, environment, and results</li><li>For Lean, check the formal statement against the source and inspect admitted proofs and extra axioms.</li></ul>',
        ),
    ].join( '' );
}

export function itemInspector( { data, items, papers, selected, edgeId, tab, results } ) {
    const edge = data.edges.find( ( record ) => record.id === edgeId );
    if ( edge ) return edgeInspector( { data, items, papers, edge, tab } );
    const item = items.get( selected );
    const paper = item.kind === 'paper' ? item : items.get( item.paperId );
    const claims = data.claims.filter( ( claim ) => claim.paperId === paper.id );
    const edges = data.edges.filter( ( record ) => record.from === paper.id || record.to === paper.id );
    let content;
    if ( tab === 'source' ) {
        content = sourceDetails( item, paper, claims, papers );
        if ( edges.length ) content += section( 'Recorded citations', citationButtons( edges, papers ) );
    } else if ( tab === 'review' ) {
        content = reviewsForPaper(
            data,
            paper,
            item.kind === 'claim' ? [ item ] : claims,
            edges,
            papers,
        );
    } else {
        content = evidenceForItem( data, item, paper, claims );
    }
    const checked = results || mapResultIndex( data );
    const relevant = item.kind === 'claim' ? [ item ] : claims;
    const rows =
        tab === 'evidence' && item.kind !== 'task'
            ? relevant.flatMap( ( c ) => checked.get( c.id ) || [] )
            : [];
    return { heading: itemHeading( item, paper, checked ), content, rows };
}
