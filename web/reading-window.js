import {
    deckCard,
    escapeText,
    externalLink,
    orderedClaims,
    readingLayerNames,
    rich,
    sourceIndex,
    sourceResult,
} from './reading.js';
import { mountExperiment } from './experiment.js';
import { expandIcon } from './paper-network.js';
import { relationTypes, importanceLabels } from './paper-relations.js';
import { evidenceItems, evidenceIndex, evidenceResult } from './evidence-reader.js';

const sourceLayer = 1;
const evidenceLayer = 2;
const captions = [ '', 'Result index', 'Evidence' ];

function createDialog( className, titleId ) {
    const dialog = document.createElement( 'dialog' );
    dialog.className = className;
    dialog.setAttribute( 'aria-labelledby', titleId );
    document.body.append( dialog );
    return dialog;
}

function savePanel( panel ) {
    return {
        scroll: panel.scrollTop,
        disclosures: Array.from( panel.querySelectorAll( 'details' ), ( item ) => item.open ),
    };
}

function restorePanel( panel, saved ) {
    if ( saved ) {
        panel.querySelectorAll( 'details' ).forEach( ( item, index ) => {
            item.open = Boolean( saved.disclosures[ index ] );
        } );
    }
    panel.scrollTop = saved?.scroll ?? 0;
}

function focusControl( control, reveal = false ) {
    control?.focus( { preventScroll: true } );
    if ( reveal ) control?.scrollIntoView( { block: 'nearest' } );
}

function layerBody( data, paper, index ) {
    return deckCard( data, paper, index, { prefix: `reader-${index}-`, readingWindow: true } );
}

function layerMarkup( data, paper, name, index, initialLayer ) {
    const caption = captions[ index ];
    const startExpanded = initialLayer === sourceLayer || initialLayer === evidenceLayer;
    // Compile the full collection of source formulas when its column first becomes visible.
    const body =
        initialLayer === evidenceLayer && index === sourceLayer
            ? '<div class="deck-body" data-deferred-sources hidden></div>'
            : layerBody( data, paper, index );
    return `<section class="reader-layer" data-layer="${index}" aria-label="${name}"${startExpanded ? ' hidden' : ''}>
        <header class="reader-layer-heading">
            <h3><span>0${index + 1}</span>${name}</h3>
            <button type="button" class="expand-button${caption ? ' reader-expand' : ''}" data-maximize="${index}"
                aria-label="${caption ? caption + ', ' : ''}Expand ${name.toLowerCase()}" title="Expand this view" aria-pressed="false">
                ${caption ? `<span class="reader-expand-label">${caption}</span>` : ''}${expandIcon}
            </button>
        </header>
        ${body}
    </section>`;
}

function readerMarkup( data, paper, initialLayer ) {
    return `<header class="reader-topbar">
        <div><span>${escapeText( paper.id )} · ${escapeText( paper.year )}</span><h2 id="reading-window-title">${escapeText( paper.shortTitle )}</h2></div>
        <div class="reader-actions">
            <button type="button" data-restore hidden>Restore all views</button>
            <button type="button" data-close-reader aria-label="Close reader">Close</button>
        </div>
    </header>
    <div class="reader-columns">${readingLayerNames.map( ( name, index ) => layerMarkup( data, paper, name, index, initialLayer ) ).join( '' )}</div>`;
}

function indexMemory() {
    return { selected: null, menuScroll: 0, results: new Map() };
}

// The evidence index can replace its buttons when a selection changes. Delegate
// events to the stable browser and resolve the focus target after rendering.
function wireIndex( browser, attribute, select ) {
    const selector = `[${attribute}]`;
    browser.addEventListener( 'click', ( event ) => {
        const button = event.target.closest( selector );
        if ( button ) select( button.getAttribute( attribute ) );
    } );
    browser.addEventListener( 'keydown', ( event ) => {
        const button = event.target.closest( selector );
        if ( !button || ![ 'ArrowUp', 'ArrowDown', 'Home', 'End' ].includes( event.key ) ) return;
        const buttons = [ ...browser.querySelectorAll( selector ) ];
        const index = buttons.indexOf( button );
        const delta = event.key === 'ArrowDown' ? 1 : -1;
        let next = ( index + delta + buttons.length ) % buttons.length;
        if ( event.key === 'Home' ) next = 0;
        if ( event.key === 'End' ) next = buttons.length - 1;
        event.preventDefault();
        select( buttons[ next ].getAttribute( attribute ) );
    } );
}

function makeBrowser( column, kind ) {
    const browser = document.createElement( 'div' );
    browser.className = kind + '-browser';
    column.querySelector( '.deck-body' ).hidden = true;
    column.append( browser );
    return browser;
}

function resultRegion( kind ) {
    return `<div class="${kind}-detail" id="reader-${kind}-content" role="region" tabindex="0"></div>`;
}

function labelResult( region, kind ) {
    const heading = region.querySelector( 'h3' );
    heading.id = `reader-active-${kind}-title`;
    region.setAttribute( 'aria-labelledby', heading.id );
}

function rememberResult( browser, kind, memory ) {
    if ( !browser || !memory.selected ) return;
    const index = browser.querySelector( '.' + kind + '-index' );
    const detail = browser.querySelector( '.' + kind + '-detail' );
    if ( !index || !detail ) return;
    memory.menuScroll = index.scrollTop;
    memory.results.set( memory.selected, {
        ...savePanel( detail ),
        notesOpen: Boolean( index.querySelector( '.evidence-check-notes' )?.open ),
    } );
}

export function createReadingWindow( data ) {
    const dialog = createDialog( 'reading-window', 'reading-window-title' );
    const papers = new Map( data.papers.map( ( paper ) => [ paper.id, paper ] ) );
    const historyByPaper = new Map();
    let paper;
    let memory;
    let opener;
    let expanded = null;
    let sourceBrowser = null;
    let evidenceBrowser = null;
    let experimentHost;
    let experimentHome;
    let experimentSettings = {};

    const column = ( index ) => dialog.querySelector( `[data-layer="${index}"]` );
    const expandButton = ( index ) => dialog.querySelector( `[data-maximize="${index}"]` );

    function remember() {
        if ( !dialog.open || !memory ) return;
        rememberResult( sourceBrowser, 'source', memory.source );
        rememberResult( evidenceBrowser, 'evidence', memory.evidence );
        for ( const section of dialog.querySelectorAll( '.reader-layer:not([hidden])' ) ) {
            const body = section.querySelector( '.deck-body' );
            if ( !body.hidden ) memory.layers.set( Number( section.dataset.layer ), savePanel( body ) );
        }
    }

    function showSources() {
        if ( sourceBrowser ) return;
        const section = column( sourceLayer );
        const claims = orderedClaims( data, paper.id );
        const saved = memory.source;
        if ( !claims.some( ( claim ) => claim.id === saved.selected ) ) {
            const openIds = new Set(
                Array.from( section.querySelectorAll( '.theorem-card[open]' ), ( card ) => card.id ),
            );
            saved.selected = (
                claims.find( ( claim ) => openIds.has( 'reader-1-result-' + claim.id ) ) || claims[ 0 ]
            )?.id;
        }

        sourceBrowser = makeBrowser( section, 'source' );
        sourceBrowser.innerHTML = sourceIndex( data, paper, saved.selected ) + resultRegion( 'source' );
        const index = sourceBrowser.querySelector( '.source-index' );
        const detail = sourceBrowser.querySelector( '.source-detail' );
        const buttons = [ ...index.querySelectorAll( '[data-source-claim]' ) ];
        function select( id, fromIndex = false ) {
            const claim = claims.find( ( item ) => item.id === id );
            if ( !claim ) return;
            if ( fromIndex ) rememberResult( sourceBrowser, 'source', saved );
            saved.selected = id;
            detail.innerHTML = sourceResult( claim );
            labelResult( detail, 'source' );
            for ( const button of buttons ) {
                if ( button.dataset.sourceClaim === id ) button.setAttribute( 'aria-current', 'true' );
                else button.removeAttribute( 'aria-current' );
            }
            restorePanel( detail, saved.results.get( id ) );
            if ( fromIndex ) focusControl( index.querySelector( '[aria-current="true"]' ), true );
        }

        wireIndex( sourceBrowser, 'data-source-claim', ( id ) => select( id, true ) );
        index.scrollTop = saved.menuScroll;
        if ( saved.selected ) select( saved.selected );
        else {
            detail.setAttribute( 'aria-label', 'Source results' );
            detail.textContent = 'No source results have been recorded for this paper.';
        }
    }

    function returnExperiment() {
        if ( experimentHome?.isConnected && experimentHost ) experimentHome.after( experimentHost );
    }

    function showEvidence() {
        if ( evidenceBrowser ) return;
        const items = evidenceItems( data, paper.id );
        const saved = memory.evidence;
        evidenceBrowser = makeBrowser( column( evidenceLayer ), 'evidence' );
        if ( !items.length ) {
            evidenceBrowser.innerHTML =
                '<p>No claims or experiments are available for this paper.</p>';
            return;
        }
        if ( !items.some( ( item ) => item.id === saved.selected ) ) {
            saved.selected = ( items.find( ( item ) => item.kind === 'experiment' ) || items[ 0 ] ).id;
        }

        function select( id, fromIndex = false ) {
            const item = items.find( ( entry ) => entry.id === id );
            if ( !item ) return;
            if ( fromIndex ) rememberResult( evidenceBrowser, 'evidence', saved );
            saved.selected = id;
            returnExperiment();
            evidenceBrowser.innerHTML = evidenceIndex( data, paper, id ) + resultRegion( 'evidence' );
            const detail = evidenceBrowser.querySelector( '.evidence-detail' );
            const index = evidenceBrowser.querySelector( '.evidence-index' );
            detail.innerHTML = evidenceResult( data, item );
            labelResult( detail, 'evidence' );
            if ( item.kind === 'experiment' && experimentHost ) {
                detail.querySelector( '.evidence-experiment-slot' ).append( experimentHost );
            }
            const previous = saved.results.get( id );
            restorePanel( detail, previous );
            const notes = index.querySelector( '.evidence-check-notes' );
            if ( notes && previous ) notes.open = previous.notesOpen;
            index.scrollTop = saved.menuScroll;
            if ( fromIndex ) focusControl( index.querySelector( '[aria-current="true"]' ), true );
        }

        wireIndex( evidenceBrowser, 'data-evidence-item', ( id ) => select( id, true ) );
        select( saved.selected );
    }

    function expand( layer ) {
        remember();
        if ( sourceBrowser && layer !== sourceLayer ) {
            sourceBrowser.remove();
            sourceBrowser = null;
            column( sourceLayer ).querySelector( '.deck-body' ).hidden = false;
        }
        if ( evidenceBrowser && layer !== evidenceLayer ) {
            returnExperiment();
            evidenceBrowser.remove();
            evidenceBrowser = null;
            column( evidenceLayer ).querySelector( '.deck-body' ).hidden = false;
        }

        if ( layer === null ) {
            const pending = column( sourceLayer ).querySelector( '[data-deferred-sources]' );
            if ( pending ) {
                pending.outerHTML = layerBody( data, paper, sourceLayer );
                restorePanel(
                    column( sourceLayer ).querySelector( '.deck-body' ),
                    memory.layers.get( sourceLayer ),
                );
            }
        }
        expanded = layer;
        dialog.classList.toggle( 'single-layer', layer !== null );
        dialog.classList.toggle( 'source-reading', layer === sourceLayer );
        dialog.classList.toggle( 'evidence-reading', layer === evidenceLayer );
        dialog.querySelector( '[data-restore]' ).hidden = layer === null;
        for ( const section of dialog.querySelectorAll( '.reader-layer' ) ) {
            const index = Number( section.dataset.layer );
            section.hidden = layer !== null && index !== layer;
            const button = section.querySelector( '[data-maximize]' );
            const caption = captions[ index ];
            const action = caption ? caption + ', ' : '';
            button.setAttribute(
                'aria-label',
                layer === null
                    ? action + 'Expand ' + readingLayerNames[ index ].toLowerCase()
                    : 'Restore all views',
            );
            button.setAttribute( 'aria-pressed', String( layer !== null ) );
            button.title = layer === null ? 'Expand this view' : 'Restore all views';
            const label = button.querySelector( '.reader-expand-label' );
            if ( label ) label.textContent = layer === null ? caption : 'Restore';
            const saved = memory.layers.get( index );
            if ( !section.hidden && saved )
                section.querySelector( '.deck-body' ).scrollTop = saved.scroll;
        }
        if ( layer === sourceLayer ) showSources();
        if ( layer === evidenceLayer ) showEvidence();
    }

    function restoreColumns() {
        const previous = expanded;
        expand( null );
        focusControl( expandButton( previous ) );
    }

    function close() {
        if ( !dialog.open ) return;
        remember();
        dialog.close();
        document.body.classList.remove( 'reading-window-open' );
        history.replaceState( null, '', location.pathname + location.search );
        focusControl( opener?.isConnected ? opener : document.getElementById( 'paper-menu-trigger' ) );
    }

    function requestedItem( layer, { claimId, evidenceId } ) {
        if (
            layer === sourceLayer &&
            claimId &&
            data.claims.some( ( claim ) => claim.paperId === paper.id && claim.id === claimId )
        ) {
            memory.source.selected = claimId;
            return '[data-source-claim][aria-current="true"]';
        }
        if ( layer === evidenceLayer && ( claimId || evidenceId ) ) {
            const items = evidenceItems( data, paper.id );
            const item =
                items.find( ( entry ) => entry.id === evidenceId ) ||
                items.find( ( entry ) => entry.claim.id === claimId );
            if ( item ) {
                memory.evidence.selected = item.id;
                return '[data-evidence-item][aria-current="true"]';
            }
        }
        return '';
    }

    function open( id, layer, trigger, options = {} ) {
        const next = papers.get( id );
        if ( !next ) return;
        remember();
        paper = next;
        if ( !historyByPaper.has( id ) )
            historyByPaper.set( id, {
                source: indexMemory(),
                evidence: indexMemory(),
                layers: new Map(),
            } );
        memory = historyByPaper.get( id );
        opener =
            trigger ||
            Array.from( document.querySelectorAll( '[data-expand-paper]' ) ).find(
                ( button ) => button.dataset.expandPaper === id,
            ) ||
            document.activeElement;
        expanded = null;
        sourceBrowser = null;
        evidenceBrowser = null;
        experimentHome = null;
        dialog.classList.remove( 'single-layer', 'source-reading', 'evidence-reading' );
        dialog.innerHTML = readerMarkup( data, paper, layer );
        experimentHost = dialog.querySelector( '.experiment' );
        if ( experimentHost ) {
            experimentHome = document.createComment( 'experiment-home' );
            experimentHost.before( experimentHome );
            mountExperiment(
                experimentHost,
                experimentSettings,
                ( settings ) => {
                    experimentSettings = settings;
                },
                'reader-',
            );
        }

        if ( !dialog.open ) dialog.showModal();
        document.body.classList.add( 'reading-window-open' );
        for ( const [ index, snapshot ] of memory.layers )
            restorePanel( column( index ).querySelector( '.deck-body' ), snapshot );
        const selector = requestedItem( layer, options );
        if ( layer === sourceLayer || layer === evidenceLayer ) expand( layer );
        focusControl(
            selector ? dialog.querySelector( selector ) : expandButton( layer ?? 0 ),
            Boolean( selector ),
        );
        history.replaceState( null, '', `#${encodeURIComponent( id )}/${layer ?? 0}` );
    }

    dialog.addEventListener( 'click', ( event ) => {
        const button = event.target.closest( 'button' );
        if ( !button ) return;
        if ( button.hasAttribute( 'data-close-reader' ) ) close();
        if ( button.hasAttribute( 'data-restore' ) ) restoreColumns();
        if ( button.hasAttribute( 'data-maximize' ) ) {
            expand( expanded === null ? Number( button.dataset.maximize ) : null );
            focusControl( button );
        }
    } );
    dialog.addEventListener( 'cancel', ( event ) => {
        event.preventDefault();
        if ( expanded === null ) close();
        else restoreColumns();
    } );
    return { open, close, dialog };
}

export function createConnectionWindow( data, openPaper ) {
    const dialog = createDialog( 'connection-window', 'connection-window-title' );
    const papers = new Map( data.papers.map( ( paper ) => [ paper.id, paper ] ) );
    let opener;

    function close() {
        dialog.close();
        focusControl( opener );
    }
    dialog.addEventListener( 'cancel', ( event ) => {
        event.preventDefault();
        close();
    } );
    dialog.addEventListener( 'click', ( event ) => {
        const button = event.target.closest( 'button' );
        if ( button?.hasAttribute( 'data-close' ) ) close();
        if ( button?.hasAttribute( 'data-paper' ) ) {
            dialog.close();
            openPaper( button.dataset.paper, undefined, opener );
        }
    } );

    return ( edge, trigger ) => {
        const from = papers.get( edge.from );
        const to = papers.get( edge.to );
        const type = relationTypes[ edge.type ];
        if ( !from || !to || !type ) return;
        opener = trigger;
        const basis =
            edge.basis === 'source_explicit'
                ? 'Explicit in the source'
                : 'Comparison of two papers';
        const arrow = [ 'citation', 'framework' ].includes( edge.type ) ? ' → ' : ' and ';
        const links = edge.sources.map( ( source ) => {
            const label = [ source.paperId, source.locator, papers.get( source.paperId )?.shortTitle ]
                .filter( Boolean )
                .join( ' · ' );
            return externalLink( source.url, label );
        } );
        const paperButtons = [ from, to ].map(
            ( paper ) =>
                `<button type="button" data-paper="${escapeText( paper.id )}">Read ${escapeText( paper.id )}</button>`,
        );

        dialog.innerHTML = `<header>
            <span>${escapeText( type.label )} · ${escapeText( importanceLabels[ edge.importance ] )}</span>
            <button type="button" data-close aria-label="Close connection details">Close</button>
        </header>
        <h2 id="connection-window-title">${escapeText( from.shortTitle )} <span>and</span> ${escapeText( to.shortTitle )}</h2>
        <p class="connection-basis">${basis} · ${escapeText( from.id )}${arrow}${escapeText( to.id )}</p>
        <h3 class="relation-label">${escapeText( edge.label )}</h3><p>${rich( edge.detail )}</p>
        <div class="connection-strength"><b>Significance</b><p>${rich( edge.importanceReason )}</p></div>
        <div class="relation-sources">${links.join( '' )}</div><div class="connection-papers">${paperButtons.join( '' )}</div>`;
        dialog.querySelector( 'header span' ).style.color = type.color;
        if ( !dialog.open ) dialog.showModal();
        focusControl( dialog.querySelector( '[data-close]' ) );
    };
}
