import { auditCorpus, discover, snapshotRange } from './discovery.js';
import { paperText } from './paper-relations.js';
import { safeExternalUrl } from './reading.js';

const inputIds = [ 'run-discovery', 'run-audit', 'agent-topic', 'date-scope', 'date-today' ];

function paperCount( count ) {
    return `${count} ${count === 1 ? 'paper' : 'papers'}`;
}

function searchMetrics( run ) {
    if ( !run.counts ) {
        return {
            Returned: run.returned,
            'Eligible records': run.candidates.length,
            Removed: run.rejected.length,
        };
    }
    const { returned, duplicates, excluded, kept } = run.counts;
    return {
        Returned: returned,
        Duplicates: duplicates,
        Ineligible: excluded,
        'Eligible records': kept,
    };
}

function auditMetrics( run ) {
    return {
        'Records retrieved': run.papers.length,
        'DOI matches': run.edges.filter( ( edge ) => edge.result === 'matched' ).length,
        'Failed requests': run.errors.length,
    };
}

function resultElements( document, openPaper, papers ) {
    function paperLabel( id ) {
        const paper = papers.get( id );
        return paper
            ? `${paper.mapLabel || paper.shortTitle || paper.title} (${paper.year})`
            : 'Paper';
    }

    function element( tag, text, className ) {
        const node = document.createElement( tag );
        if ( text != null ) node.textContent = text;
        if ( className ) node.className = className;
        return node;
    }

    function appendLink( parent, url, label ) {
        const href = safeExternalUrl( url );
        if ( !href ) return;
        const link = element( 'a', label );
        link.href = href;
        link.target = '_blank';
        link.rel = 'noopener';
        parent.append( link );
    }

    function details( label, className ) {
        const section = element( 'details', null, className );
        section.append( element( 'summary', label ) );
        return section;
    }

    function appendReferences( card, paper ) {
        const citations = element( 'p', 'Cites core papers: ' );
        const sources = details( 'Metadata evidence' );
        for ( const { to, locator } of paper.links ) {
            const label = paperLabel( to );
            const button = element( 'button', label, 'relation-link' );
            button.type = 'button';
            button.onclick = () => openPaper( to );
            citations.append( button, ' ' );
            sources.append( element( 'p', `${label} · ${locator}` ) );
        }
        appendLink( sources, paper.source, 'Crossref record' );
        card.append( citations, sources );
    }

    function candidateCard( paper, showReferences = false ) {
        const card = element( 'article', null, 'candidate-card' );
        const authors = Array.isArray( paper.authors )
            ? paper.authors.filter( Boolean ).join( ' · ' )
            : paper.authors;
        const count = paper.citationCount;
        const citations = Number.isInteger( count )
            ? `${count} Crossref ${count === 1 ? 'citation' : 'citations'}`
            : 'Citation count unavailable';
        card.append(
            element( 'strong', paper.title ),
            element( 'p', [ authors || 'Authors unavailable', paper.year, citations ].join( ' · ' ) ),
        );
        appendLink( card, paper.url, paper.doi );
        if ( paper.alternateDois?.length ) {
            card.append(
                element(
                    'p',
                    'Check versions with the same title: ' + paper.alternateDois.join( ', ' ),
                    'notice',
                ),
            );
        }
        if ( showReferences ) appendReferences( card, paper );
        return card;
    }

    const empty = ( message ) => element( 'p', message, 'discovery-empty' );

    function candidateGroup( results, { title, subtitle, papers, emptyMessage, showReferences } ) {
        const heading = element( 'h3', title + ' ' );
        heading.append( element( 'small', subtitle ) );
        results.append( heading );
        if ( !papers.length ) results.append( empty( emptyMessage ) );
        for ( const paper of papers ) results.append( candidateCard( paper, showReferences ) );
    }

    function screeningDetails( run ) {
        const screening = details( 'Screening decisions', 'discovery-run-details' );
        if ( !run.counts ) {
            screening.append(
                element(
                    'p',
                    `This snapshot combines duplicates and ineligible records. Total removed: ${run.rejected.length}.`,
                ),
            );
        }
        for ( const note of run.limitations ) screening.append( element( 'p', note ) );
        screening.append( element( 'h4', `Excluded or duplicate records (${run.rejected.length})` ) );
        for ( const row of run.rejected )
            screening.append( element( 'p', `${row.doi} · ${row.reason}` ) );
        return screening;
    }

    function showSearch( results, run ) {
        if ( !run.candidates.length ) {
            results.append(
                empty( 'No eligible papers. Try different keywords or a wider date range.' ),
            );
        } else {
            candidateGroup( results, {
                title: 'Core candidates',
                subtitle: 'Ranked by citation count at retrieval',
                papers: run.proposedCores,
                emptyMessage:
                    'Versions with matching titles need review. No core candidates proposed.',
            } );
            candidateGroup( results, {
                title: 'Candidates citing a core paper',
                subtitle: paperCount( run.secondary.length ),
                papers: run.secondary,
                emptyMessage: 'No candidate reference list contained a core paper’s DOI.',
                showReferences: true,
            } );
            const eligible = details(
                `All eligible records (${run.candidates.length})`,
                'discovery-run-details',
            );
            for ( const paper of run.candidates ) eligible.append( candidateCard( paper ) );
            results.append( eligible );
        }
        results.append( screeningDetails( run ) );
    }

    function showAudit( results, run ) {
        results.append(
            empty(
                'The original bibliography can confirm a citation even when its DOI is missing from the metadata.',
            ),
        );
        for ( const edge of run.edges ) {
            const card = element( 'article', null, 'candidate-card' );
            const status = edge.result === 'matched' ? 'Matched' : 'No metadata match';
            card.append(
                element( 'strong', `${paperLabel( edge.from )} → ${paperLabel( edge.to )} · ${status}` ),
                element( 'p', edge.locator ),
            );
            appendLink( card, edge.source, 'Original reference' );
            results.append( card );
        }
        for ( const error of run.errors )
            results.append(
                element( 'p', `${paperLabel( error.paperId )} · ${error.message}`, 'notice' ),
            );
    }

    function showMetrics( container, metrics ) {
        container.replaceChildren();
        for ( const [ label, count ] of Object.entries( metrics ) ) {
            const metric = element( 'span', label + ' ' );
            metric.append( element( 'b', count ) );
            container.append( metric );
        }
    }
    return { element, empty, showSearch, showAudit, showMetrics };
}

export function createDiscoveryView( {
    document,
    state,
    openPaper,
    services = { discover, auditCorpus },
} ) {
    const byId = ( id ) => document.getElementById( id );
    const papers = new Map( state.data.papers.map( ( paper ) => [ paper.id, paper ] ) );
    const { element, empty, showSearch, showAudit, showMetrics } = resultElements(
        document,
        openPaper,
        papers,
    );

    function renderRun() {
        const { run } = state;
        const results = byId( 'run-results' );
        const query = byId( 'run-query' );
        const download = byId( 'download-run' );
        const summary = byId( 'run-summary' );
        const metrics = byId( 'run-metrics' );
        const searching = run?.kind === 'discovery';
        results.replaceChildren();
        query.hidden = !searching;
        query.textContent = '';
        download.disabled = !run;
        if ( !run ) {
            summary.textContent = 'Search results';
            showMetrics( metrics, {} );
            results.append(
                empty(
                    state.snapshotUnavailable
                        ? 'The saved search could not be loaded. Run a search to see results.'
                        : 'Run a search to see results.',
                ),
            );
            return;
        }

        const checkedAt = new Date( run.checkedAt ).toLocaleString( 'en-US', { hour12: false } );
        if ( searching ) {
            summary.textContent = `${state.runLive ? 'Search results' : 'Saved search results'} · ${checkedAt}`;
            download.textContent = 'Export search results';
            query.textContent = `Publications through ${snapshotRange( run ).until} · Keywords: ${run.query}`;
            showMetrics( metrics, searchMetrics( run ) );
            showSearch( results, run );
        } else {
            summary.textContent = `Citation check results · ${checkedAt}`;
            download.textContent = 'Export citation results';
            showMetrics( metrics, auditMetrics( run ) );
            showAudit( results, run );
        }
    }

    function setBusy( busy, cancel, trigger, inputs ) {
        state.busy = busy;
        if ( busy ) {
            cancel.hidden = false;
            cancel.disabled = false;
            if ( document.activeElement === trigger ) cancel.focus( { preventScroll: true } );
        }
        for ( const input of inputs ) input.disabled = busy;
        if ( !busy ) {
            const restore = document.activeElement === cancel;
            cancel.disabled = true;
            cancel.hidden = true;
            if ( restore ) trigger.focus( { preventScroll: true } );
        }
    }

    function startService( audit, options ) {
        const { papers, edges, scope } = state.data;
        if ( audit ) return services.auditCorpus( { ...options, papers, edges, scope } );
        return services.discover( {
            ...options,
            scope,
            topic: byId( 'agent-topic' ).value,
            dateMode: byId( 'date-today' ).checked ? 'today' : 'scope',
            cores: papers.filter( ( paper ) => paper.tier === 'core' ),
        } );
    }

    async function runAgent( mode ) {
        if ( state.busy ) return;
        const audit = mode === 'audit';
        const trigger = byId( audit ? 'run-audit' : 'run-discovery' );
        const cancel = byId( audit ? 'cancel-audit' : 'cancel-run' );
        const inputs = inputIds.map( byId );
        const status = byId( 'agent-status' );
        const log = byId( 'agent-log' );
        const logDetails = byId( 'run-log-details' );
        const controller = new AbortController();
        state.controller = controller;
        setBusy( true, cancel, trigger, inputs );
        log.replaceChildren();
        logDetails.hidden = false;
        logDetails.open = false;
        status.textContent = audit ? 'Checking atlas citations…' : 'Searching for papers…';
        function onEvent( { message } ) {
            const text = audit ? paperText( message, papers ) : message;
            log.append( element( 'li', text ) );
            status.textContent = text;
        }

        try {
            const result = await startService( audit, { signal: controller.signal, onEvent } );
            controller.signal.throwIfAborted();
            state.run = result;
            state.runLive = true;
            renderRun();
            const count = result.candidates?.length;
            status.textContent = audit
                ? 'Citation check complete.'
                : `Search complete. ${count} eligible ${count === 1 ? 'paper' : 'papers'}.`;
        } catch ( error ) {
            const reason = controller.signal.aborted
                ? 'Canceled.'
                : `Could not finish: ${error.message}.`;
            status.textContent =
                reason +
                ( state.run ? ' Previous results are available below.' : ' You can try again.' );
        } finally {
            state.controller = null;
            setBusy( false, cancel, trigger, inputs );
        }
    }
    return { renderRun, runAgent };
}
