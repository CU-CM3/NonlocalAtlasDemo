import { escapeText as esc, externalLink } from './reading.js';
import {
    paperConnections,
    relationTypes,
    relationWidth,
    importanceLabels,
    pairKey,
    groupConnections,
    visibleConnections,
    connectionName,
} from './paper-relations.js';

import { connectionGeometry } from './map-geometry.js';

export {
    connectionGeometry,
    crossesBox,
    directionArrow,
    parallelRoute,
    connectionRoute,
} from './map-geometry.js';

export const expandIcon =
    '<svg viewBox="0 0 24 24" aria-hidden="true"><path d="M3 12h18M8 7l-5 5 5 5M16 7l5 5-5 5"/></svg>';
export const connectionWidth = relationWidth;

// Keep card sizes readable while giving connectors about 15% more center spacing.
const cardPositions = {
    C2: [ 1135, 698 ],
    N2: [ 641, 733 ],
    S02: [ 1630, 733 ],
    N3: [ 888, 1066 ],
    S12: [ 1382, 1066 ],
    S01: [ 871, 227 ],
    S03: [ 1365, 227 ],
    S04: [ 100, 595 ],
    S05: [ 100, 986 ],
    S08: [ 434, 1469 ],
    S09: [ 905, 1515 ],
    S10: [ 1388, 1515 ],
    S06: [ 1871, 1469 ],
    S13: [ 2170, 595 ],
    S14: [ 2170, 986 ],
};

export function paperPositions( papers ) {
    return new Map(
        papers.map( ( p, i ) => {
            const [ x, y ] = cardPositions[ p.id ] || [
                100 + ( i % 4 ) * 495,
                227 + Math.floor( i / 4 ) * 391,
            ];
            return [ p.id, { x, y, w: 370, h: 260 } ];
        } ),
    );
}

export function boundsOf( boxes ) {
    const rows = [ ...boxes ];
    if ( !rows.length ) return { x: 0, y: 0, w: 1000, h: 600 };
    const x = Math.min( ...rows.map( ( b ) => b.x ) );
    const y = Math.min( ...rows.map( ( b ) => b.y ) );
    return {
        x,
        y,
        w: Math.max( ...rows.map( ( b ) => b.x + b.w ) ) - x,
        h: Math.max( ...rows.map( ( b ) => b.y + b.h ) ) - y,
    };
}

export function primaryConnections( data, positions = paperPositions( data.papers ) ) {
    const core = new Set(
        data.papers.filter( ( paper ) => paper.tier === 'core' ).map( ( paper ) => paper.id ),
    );
    const connections = paperConnections( data );
    const pairs = groupConnections( connections );
    const primary = new Set(
        connections.filter( ( { from, to } ) => core.has( from ) && core.has( to ) ).map( ( { id } ) => id ),
    );
    const distance = ( { from, to } ) => {
        const source = positions.get( from );
        const target = positions.get( to );
        return Math.hypot( source.x - target.x, source.y - target.y );
    };
    for ( const paper of data.papers ) {
        if ( core.has( paper.id ) ) continue;
        const candidates = connections.filter(
            ( { from, to } ) =>
                ( from === paper.id && core.has( to ) ) || ( to === paper.id && core.has( from ) ),
        );
        candidates.sort( ( a, b ) => relationWidth( b ) - relationWidth( a ) || distance( a ) - distance( b ) );
        if ( !candidates.length ) continue;
        for ( const connection of pairs.get( pairKey( candidates[ 0 ] ) ) ) primary.add( connection.id );
    }
    return primary;
}

function legendLine( label, width, dash = '' ) {
    return `<p class="line-key-row">
        <svg viewBox="0 0 64 16" aria-hidden="true">
            <path d="M3 8H61" fill="none" stroke="currentColor" stroke-width="${width}" stroke-dasharray="${dash}"/>
        </svg>
        <span>${esc( label )}</span>
    </p>`;
}

function lineKey() {
    const colors = Object.values( relationTypes )
        .map( ( { color, label } ) => `<span><i style="background: ${color}"></i>${esc( label )}</span>` )
        .join( '' );
    const strengths = Object.entries( importanceLabels )
        .map( ( [ importance, label ] ) => legendLine( label, relationWidth( { importance } ) ) )
        .join( '' );

    return `<details class="line-key">
        <summary>Legend</summary>
        <div class="line-key-panel" tabindex="0" role="region" aria-label="Connection legend">
            <section>
                <h3>Color · relation type</h3>
                <div class="line-key-colors">${colors}</div>
            </section>
            <section>
                <h3>Width · connection strength</h3>
                ${strengths}
                <p class="line-key-note">Within each relation type, thicker lines mark closer connections.</p>
            </section>
            <section>
                <h3>Line style · source</h3>
                ${legendLine( 'Solid: explicitly stated in the source', 2.5 )}
                ${legendLine( 'Dashed: comparison of the two papers', 2.5, relationTypes.problem.dash )}
                <p class="line-key-note">The spacing of dashes has no additional meaning.</p>
            </section>
            <section>
                <h3>Arrows · direction</h3>
                <p>A → B means that A cites B or builds on its framework.</p>
                <p class="line-key-note">Shared problems and method comparisons have no direction.</p>
            </section>
            <p class="line-key-footer">Select a line to inspect the rationale and the supporting sources.</p>
        </div>
    </details>`;
}

function connectionPaths( connection ) {
    const { id, type, from, to, basis, importance } = connection;
    const { color, dash, label } = relationTypes[ type ];
    const name = `${connectionName( connection )}: ${label}, ${importanceLabels[ importance ]}`;
    const wireStyle = `stroke-width: ${relationWidth( connection )}; stroke-dasharray: ${basis === 'curated_comparison' ? dash : ''}`;
    return `<g class="network-edge" data-edge="${esc( id )}" data-type="${esc( type )}"
        data-from="${esc( from )}" data-to="${esc( to )}" style="--relation-color: ${color}">
        <path class="network-wire" style="${wireStyle}"/>
        <path class="network-arrow" aria-hidden="true"/>
        <path class="network-hit" tabindex="0" role="button" aria-label="${esc( name )}"/>
    </g>`;
}

function paperCard( paper, box ) {
    const id = esc( paper.id );
    const style = `left: ${box.x}px; top: ${box.y}px; width: ${box.w}px; height: ${box.h}px`;
    const keywords = ( paper.keywords || [] ).map( ( word ) => `<li>${esc( word )}</li>` ).join( '' );
    return `<article class="network-card ${esc( paper.tier )}" aria-labelledby="map-paper-${id}"
        id="deck-${id}" data-paper="${id}" style="${style}">
        <header>
            <span><b>${id}</b><span>${esc( paper.year )}</span></span>
            <button class="expand-button" data-expand-paper="${id}" title="Open the three reading views"
                aria-label="Open ${id} in three reading views">${expandIcon}</button>
        </header>
        <h2 class="network-card-heading">
            <button id="map-paper-${id}" class="network-title" data-read-paper="${id}">${esc( paper.title )}</button>
        </h2>
        <p class="network-authors">${paper.authors.map( esc ).join( ' · ' )}</p>
        <ul class="network-keywords">${keywords}</ul>
        <footer>
            ${externalLink( paper.url, 'DOI', `Open DOI for ${paper.id}` )}
            <button data-focus-paper="${id}" aria-label="Connections for ${id}" aria-pressed="false">Connections</button>
        </footer>
    </article>`;
}

function relationFilter( [ type, { color, label, description } ] ) {
    const id = esc( type );
    return `<span class="legend-item">
        <button data-relation-type="${id}" aria-pressed="true" aria-describedby="relation-help-${id}"
            style="--relation-color: ${color}"><i></i>${esc( label )}</button>
        <span class="legend-help" role="tooltip" id="relation-help-${id}">${esc( description )}</span>
    </span>`;
}

export function networkPage( data, query = '', secondary = true ) {
    const search = query.trim().toLowerCase();
    const papers = data.papers.filter( ( paper ) => {
        if ( !secondary && paper.tier !== 'core' ) return false;
        const fields = [
            paper.id,
            paper.title,
            paper.shortTitle,
            paper.doi,
            ...paper.authors,
            ...( paper.keywords || [] ),
        ];
        return !search || fields.join( ' ' ).toLowerCase().includes( search );
    } );
    const positions = paperPositions( data.papers );
    const ids = new Set( papers.map( ( paper ) => paper.id ) );
    const lines = paperConnections( data )
        .filter( ( { from, to } ) => ids.has( from ) && ids.has( to ) )
        .map( connectionPaths )
        .join( '' );
    const cards = papers.map( ( paper ) => paperCard( paper, positions.get( paper.id ) ) ).join( '' );
    const options = papers
        .map( ( paper ) => {
            const tier = paper.tier === 'secondary' ? 'Related' : 'Core';
            return `<option value="${esc( paper.id )}">${esc( `${tier} · ${paper.id} · ${paper.shortTitle}` )}</option>`;
        } )
        .join( '' );
    const filters = Object.entries( relationTypes ).map( relationFilter ).join( '' );
    const coreCount = data.papers.filter( ( paper ) => paper.tier === 'core' ).length;
    const citationCount = data.edges.filter( ( edge ) => edge.kind === 'cites' ).length;
    const empty = papers.length
        ? ''
        : `<p class="network-empty">No papers match. ${secondary ? 'Try another keyword.' : 'Try another keyword or include related papers.'}</p>`;

    return `<header class="atlas-heading">
        <div>
            <h1>Nonlocal diffusion literature</h1>
            <p>Select a paper to read its results and evidence. Select a line to inspect the connection.</p>
        </div>
        <dl class="atlas-totals">
            <div><dt>Papers</dt><dd>${data.papers.length}</dd></div>
            <div><dt>Citations</dt><dd>${citationCount}</dd></div>
        </dl>
    </header>
    <section class="network-shell" aria-label="Paper network">
        <div class="network-toolbar">
            <div class="network-search">
                <select class="paper-scope" aria-label="Paper scope">
                    <option value="core" ${secondary ? '' : 'selected'}>Core (${coreCount})</option>
                    <option value="all" ${secondary ? 'selected' : ''}>All (${data.papers.length})</option>
                </select>
                <label>
                    <span class="sr-only">Search papers, authors, or keywords</span>
                    <input id="deck-search" type="search" value="${esc( query )}" placeholder="Search papers">
                </label>
                <select class="paper-locator" aria-label="Locate a paper on the map">
                    <option value="">Locate paper</option>
                    ${options}
                </select>
            </div>
            <div class="network-legend" role="group" aria-label="Filter connection types">
                ${lineKey()}
                ${filters}
            </div>
            <div class="network-controls" role="group" aria-label="Map controls">
                <button data-net-action="out" aria-label="Zoom out">−</button>
                <output class="network-scale" aria-label="Zoom level"></output>
                <button data-net-action="in" aria-label="Zoom in">+</button>
                <button data-net-action="fit">Fit all</button>
                <button data-net-action="clear" hidden>Clear focus</button>
            </div>
        </div>
        <div class="network-viewport" data-query="${esc( query )}" tabindex="0" role="region"
            aria-label="Paper canvas. Use the arrow keys to pan and plus or minus to zoom.">
            <div class="network-world" style="width: 2700px; height: 1900px">
                <svg class="network-lines" width="2700" height="1900" role="group" aria-label="Connections between papers">
                    ${lines}
                </svg>
                ${cards}
            </div>
        </div>
        ${empty}
        <div class="network-tooltip" role="tooltip" hidden></div>
    </section>`;
}

export function mountNetwork( root, data, memory, { openPaper, openConnection, setScope } ) {
    const viewport = root.querySelector( '.network-viewport' );
    const allPapers = root.querySelector( '.paper-scope' ).value === 'all';
    const world = root.querySelector( '.network-world' );
    const tip = root.querySelector( '.network-tooltip' );
    const cards = [ ...root.querySelectorAll( '.network-card' ) ];
    const positions = paperPositions( data.papers );
    const ids = new Set( cards.map( ( c ) => c.dataset.paper ) );
    const query = viewport.dataset.query;
    const paperKey = [ ...ids ].sort().join( '|' );
    const changedScope = memory.paperKey !== paperKey;
    const connections = paperConnections( data ).filter( ( r ) => ids.has( r.from ) && ids.has( r.to ) );
    const nodes = new Map(
        [ ...root.querySelectorAll( '.network-edge' ) ].map( ( g ) => [ g.dataset.edge, g ] ),
    );
    const primary = primaryConnections( data, positions );
    const enabled = new Set( memory.enabled || Object.keys( relationTypes ) );
    let pose = memory.query === query ? memory.pose : null;
    let focus = ids.has( memory.focus ) ? memory.focus : null;
    let drag = null;
    let overview = memory.query === query && !!memory.overview;
    let savedPose = memory.savedPose;
    let hover = null;
    memory.focus = focus;
    const visiblePositions = new Map( [ ...positions ].filter( ( [ id ] ) => ids.has( id ) ) );
    let geometryZoom = null;
    // Routing depends on zoom and the visible papers. Hover and focus only change presentation.
    function updateGeometry() {
        if ( geometryZoom === pose.z ) return;
        const geometry = connectionGeometry( connections, visiblePositions, pose.z );
        geometryZoom = pose.z;
        for ( const { id } of connections ) {
            const group = nodes.get( id );
            const { d, arrowD } = geometry.get( id );
            group.querySelector( '.network-wire' ).setAttribute( 'd', d );
            group.querySelector( '.network-hit' ).setAttribute( 'd', d );
            group.querySelector( '.network-arrow' ).setAttribute( 'd', arrowD );
        }
    }

    function updateEdges() {
        const active = focus || hover;
        const visible = new Set(
            visibleConnections( connections, primary, enabled, active ).map( ( { id } ) => id ),
        );
        updateGeometry();
        for ( const r of connections ) {
            const g = nodes.get( r.id );
            const hit = g.querySelector( '.network-hit' );
            const related = active && ( r.from === active || r.to === active );
            const inactive = !!focus && !related;
            g.style.display = visible.has( r.id ) ? '' : 'none';
            g.classList.toggle( 'highlighted', !!related );
            g.classList.toggle( 'faded', !!active && !related );
            g.classList.toggle( 'inactive', inactive );
            hit.setAttribute( 'tabindex', inactive ? '-1' : '0' );
            hit.setAttribute( 'aria-disabled', String( inactive ) );
        }
        cards.forEach( ( c ) => c.classList.toggle( 'chosen', c.dataset.paper === active ) );
    }

    function paintTransform() {
        world.style.transform = `translate(${pose.x}px, ${pose.y}px) scale(${pose.z})`;
    }

    function applyCamera() {
        paintTransform();
        root.querySelector( '.network-scale' ).value = Math.round( pose.z * 100 ) + '%';
        memory.pose = { ...pose };
        memory.query = query;
        memory.paperKey = paperKey;
        memory.overview = overview;
        memory.savedPose = savedPose;
        root.querySelector( '[data-net-action="fit"]' ).textContent = overview
            ? 'Return to view'
            : 'Fit all';
        tip.hidden = true;
        updateEdges();
    }

    function fitCamera( all = allPapers, w = viewport.clientWidth, h = viewport.clientHeight ) {
        let targets =
            all || query
                ? cards
                : cards.filter(
                      ( c ) => data.papers.find( ( p ) => p.id === c.dataset.paper )?.tier === 'core',
                  );
        if ( !targets.length ) targets = cards;
        // On a phone, center a readable paper first. The overview still fits the full network.
        if ( !all && w < 650 ) targets = targets.slice( 0, 1 );
        const bounds = boundsOf( targets.map( ( c ) => positions.get( c.dataset.paper ) ) );
        const z = Math.min( 1, Math.max( 1, w - 32 ) / bounds.w, Math.max( 1, h - 32 ) / bounds.h );
        return {
            x: ( w - bounds.w * z ) / 2 - bounds.x * z,
            y: ( h - bounds.h * z ) / 2 - bounds.y * z,
            z,
        };
    }

    function toggleOverview() {
        if ( !overview ) {
            savedPose = { ...pose };
            pose = fitCamera( true );
            overview = true;
        } else {
            pose = savedPose || fitCamera();
            overview = false;
        }
        applyCamera();
    }

    function zoomAt( factor, x = viewport.clientWidth / 2, y = viewport.clientHeight / 2 ) {
        const z = Math.max( Math.min( 0.15, pose.z ), Math.min( 1.6, pose.z * factor ) );
        const k = z / pose.z;
        pose = { x: x - ( x - pose.x ) * k, y: y - ( y - pose.y ) * k, z };
        applyCamera();
    }

    function syncFocus() {
        const clear = root.querySelector( '[data-net-action="clear"]' );
        clear.hidden = !focus;
        clear.textContent = focus ? 'Clear ' + focus + ' focus' : 'Clear focus';
        root.querySelectorAll( '[data-focus-paper]' ).forEach( ( b ) =>
            b.setAttribute( 'aria-pressed', b.dataset.focusPaper === focus ),
        );
    }

    function setFocus( id ) {
        const previous = focus;
        const clear = root.querySelector( '[data-net-action="clear"]' );
        const returnFocus = document.activeElement === clear;
        focus = focus === id ? null : id;
        memory.focus = focus;
        hover = null;
        tip.hidden = true;
        syncFocus();
        updateEdges();
        if ( returnFocus && !focus )
            (
                [ ...root.querySelectorAll( '[data-focus-paper]' ) ].find(
                    ( button ) => button.dataset.focusPaper === previous,
                ) || viewport
            ).focus( { preventScroll: true } );
    }

    function bindPaperCards() {
        for ( const button of root.querySelectorAll( '[data-expand-paper], [data-read-paper]' ) ) {
            button.onclick = () =>
                openPaper(
                    button.dataset.expandPaper || button.dataset.readPaper,
                    undefined,
                    button,
                );
        }
        for ( const button of root.querySelectorAll( '[data-focus-paper]' ) ) {
            button.onclick = () => setFocus( button.dataset.focusPaper );
        }
        for ( const card of cards ) {
            card.onpointerenter = () => {
                hover = card.dataset.paper;
                updateEdges();
            };
            card.onpointerleave = () => {
                hover = null;
                updateEdges();
            };
            card.onfocusin = () => {
                hover = card.dataset.paper;
                updateEdges();
            };
            card.onfocusout = ( e ) => {
                if ( !card.contains( e.relatedTarget ) ) {
                    hover = null;
                    updateEdges();
                }
            };
        }
    }

    function bindConnection( r ) {
        const g = nodes.get( r.id );
        const hit = g.querySelector( '.network-hit' );
        const label = `${connectionName( r )} · ${relationTypes[ r.type ].label} · ${importanceLabels[ r.importance ]}: ${r.label}`;
        const interactive = () =>
            g.style.display !== 'none' && ( !focus || r.from === focus || r.to === focus );

        const brief = ( event ) => {
            if ( drag || !interactive() ) return;
            tip.textContent = label;
            tip.hidden = false;
            const box = root.querySelector( '.network-shell' ).getBoundingClientRect();
            const rect = hit.getBoundingClientRect();
            tip.style.left =
                Math.max(
                    8,
                    Math.min(
                        ( event?.clientX ?? rect.left + rect.width / 2 ) - box.left + 10,
                        box.width - tip.offsetWidth - 8,
                    ),
                ) + 'px';
            tip.style.top =
                Math.max(
                    48,
                    Math.min(
                        ( event?.clientY ?? rect.top + rect.height / 2 ) - box.top + 12,
                        box.height - tip.offsetHeight - 8,
                    ),
                ) + 'px';
        };

        hit.onpointerenter = brief;
        hit.onpointermove = brief;
        hit.onfocus = () => brief();
        hit.onblur = hit.onpointerleave = () => ( tip.hidden = true );

        const open = () => {
            tip.hidden = true;
            if ( interactive() ) openConnection( r, hit );
        };

        hit.onclick = open;
        hit.onkeydown = ( e ) => {
            if ( e.key === 'Enter' || e.key === ' ' ) {
                e.preventDefault();
                open();
            }
        };
    }

    bindPaperCards();
    for ( const connection of connections ) bindConnection( connection );

    for ( const b of root.querySelectorAll( '[data-relation-type]' ) ) {
        const item = b.parentElement;
        item.onpointerenter = () => item.classList.remove( 'help-dismissed' );
        b.onfocus = () => item.classList.remove( 'help-dismissed' );
        b.setAttribute( 'aria-pressed', enabled.has( b.dataset.relationType ) );
        b.onclick = () => {
            const type = b.dataset.relationType;
            enabled.has( type ) ? enabled.delete( type ) : enabled.add( type );
            memory.enabled = [ ...enabled ];
            b.setAttribute( 'aria-pressed', enabled.has( type ) );
            hover = null;
            tip.hidden = true;
            updateEdges();
        };
    }

    const key = root.querySelector( '.line-key' );
    const closeKey = ( e ) => {
        if ( !key.contains( e.target ) ) key.open = false;
    };
    document.addEventListener( 'pointerdown', closeKey );

    const dismissHelp = ( e ) => {
        if ( e.key === 'Escape' ) {
            if ( key.open ) {
                const within = key.contains( document.activeElement );
                key.open = false;
                if ( within ) key.querySelector( 'summary' ).focus( { preventScroll: true } );
            }
            root.querySelectorAll( '.legend-item' ).forEach( ( item ) =>
                item.classList.add( 'help-dismissed' ),
            );
            tip.hidden = true;
        }
    };

    document.addEventListener( 'keydown', dismissHelp );

    root.querySelector( '.paper-scope' ).onchange = ( e ) => setScope( e.target.value === 'all' );
    root.querySelector( '.paper-locator' ).onchange = ( e ) => {
        const b = positions.get( e.target.value );
        if ( !b ) return;
        overview = false;
        const z = Math.max( 0.9, pose.z );
        pose = {
            x: viewport.clientWidth / 2 - ( b.x + b.w / 2 ) * z,
            y: viewport.clientHeight / 2 - ( b.y + b.h / 2 ) * z,
            z,
        };
        applyCamera();
        root.querySelector( '[data-expand-paper="' + CSS.escape( e.target.value ) + '"]' )?.focus( {
            preventScroll: true,
        } );
    };
    root.querySelectorAll( '[data-net-action]' ).forEach(
        ( b ) =>
            ( b.onclick = () => {
                const action = b.dataset.netAction;
                if ( action === 'fit' ) toggleOverview();
                else if ( action === 'clear' ) setFocus( focus );
                else zoomAt( action === 'in' ? 1.2 : 1 / 1.2 );
            } ),
    );

    const canvasListeners = new AbortController();
    function bindCanvasGestures() {
        viewport.onpointerdown = ( e ) => {
            if (
                e.button !== 0 ||
                drag ||
                e.target.closest( 'button, a, select, input, .network-card, .network-hit' )
            )
                return;
            drag = { x: e.clientX, y: e.clientY, pose: { ...pose }, id: e.pointerId };
            viewport.setPointerCapture( e.pointerId );
            tip.hidden = true;
            viewport.classList.add( 'dragging' );
        };
        viewport.onpointermove = ( e ) => {
            if ( !drag || drag.id !== e.pointerId ) return;
            pose = {
                ...drag.pose,
                x: drag.pose.x + e.clientX - drag.x,
                y: drag.pose.y + e.clientY - drag.y,
            };
            paintTransform();
            memory.pose = { ...pose };
        };

        const stop = ( e ) => {
            if ( !drag || e.pointerId !== drag.id ) return;
            if ( viewport.hasPointerCapture( drag.id ) ) viewport.releasePointerCapture( drag.id );
            drag = null;
            viewport.classList.remove( 'dragging' );
        };

        viewport.onpointerup = stop;
        viewport.onpointercancel = stop;
        viewport.onlostpointercapture = stop;
        viewport.addEventListener(
            'wheel',
            ( e ) => {
                if ( e.ctrlKey || e.metaKey ) {
                    e.preventDefault();
                    const r = viewport.getBoundingClientRect();
                    zoomAt( e.deltaY > 0 ? 0.9 : 1.1, e.clientX - r.left, e.clientY - r.top );
                } else {
                    e.preventDefault();
                    pose.x -= e.deltaX;
                    pose.y -= e.deltaY;
                    applyCamera();
                }
            },
            { passive: false, signal: canvasListeners.signal },
        );

        // Bring keyboard-focused controls into the transformed canvas without changing zoom.
        viewport.addEventListener(
            'focusin',
            ( e ) => {
                if ( e.target === viewport || !e.target.matches( ':focus-visible' ) ) return;
                const control = e.target.getBoundingClientRect();
                const frame = viewport.getBoundingClientRect();
                const inset = 6;
                if (
                    control.left >= frame.left + inset &&
                    control.right <= frame.right - inset &&
                    control.top >= frame.top + inset &&
                    control.bottom <= frame.bottom - inset
                )
                    return;
                if (
                    e.target.classList.contains( 'network-hit' ) &&
                    control.right >= frame.left &&
                    control.left <= frame.right &&
                    control.bottom >= frame.top &&
                    control.top <= frame.bottom
                )
                    return;
                pose = {
                    ...pose,
                    x: pose.x + frame.left + frame.width / 2 - control.left - control.width / 2,
                    y: pose.y + frame.top + frame.height / 2 - control.top - control.height / 2,
                };
                applyCamera();
            },
            { signal: canvasListeners.signal },
        );
        viewport.onkeydown = ( e ) => {
            if ( e.target !== viewport || e.ctrlKey || e.metaKey || e.altKey ) return;
            if ( [ 'ArrowLeft', 'ArrowRight', 'ArrowUp', 'ArrowDown' ].includes( e.key ) ) {
                e.preventDefault();
                pose.x += e.key === 'ArrowLeft' ? 70 : e.key === 'ArrowRight' ? -70 : 0;
                pose.y += e.key === 'ArrowUp' ? 70 : e.key === 'ArrowDown' ? -70 : 0;
                applyCamera();
            }
            if ( e.key === '+' || e.key === '=' ) zoomAt( 1.2 );
            if ( e.key === '-' ) zoomAt( 1 / 1.2 );
            if ( e.key === 'Home' ) {
                e.preventDefault();
                pose = fitCamera();
                overview = false;
                applyCamera();
            }
        };
    }

    bindCanvasGestures();

    if ( memory.revealScope ) {
        if ( !overview ) savedPose = pose || fitCamera();
        pose = fitCamera( true );
        overview = true;
        memory.revealScope = false;
    } else if ( overview && changedScope ) pose = fitCamera( true );
    else if ( !pose ) pose = fitCamera();
    applyCamera();
    syncFocus();

    let previousWidth = viewport.clientWidth;
    let previousHeight = viewport.clientHeight;
    const observer = new ResizeObserver( () => {
        const w = viewport.clientWidth;
        const h = viewport.clientHeight;
        if ( !w || !h || ( w === previousWidth && h === previousHeight ) ) return;
        // Keep an untouched full-map view fitted when the viewport changes size.
        const previousFit = fitCamera( true, previousWidth, previousHeight );
        if (
            overview ||
            ( allPapers &&
                pose.x === previousFit.x &&
                pose.y === previousFit.y &&
                pose.z === previousFit.z )
        )
            pose = fitCamera( true );
        else
            pose = {
                ...pose,
                x: pose.x + ( w - previousWidth ) / 2,
                y: pose.y + ( h - previousHeight ) / 2,
            };
        previousWidth = w;
        previousHeight = h;
        applyCamera();
    } );
    observer.observe( viewport );
    return () => {
        observer.disconnect();
        canvasListeners.abort();
        document.removeEventListener( 'keydown', dismissHelp );
        document.removeEventListener( 'pointerdown', closeKey );
    };
}
