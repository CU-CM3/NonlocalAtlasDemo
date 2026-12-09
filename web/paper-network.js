import { escapeText as esc, externalLink } from './reading.js';
import {
    paperConnections,
    relationTypes,
    relationWidth,
    importanceLevels,
    importanceScore,
    importanceText,
    pairKey,
    groupConnections,
    visibleConnections,
    connectionName,
} from './paper-relations.js';

import { paperGroupLayout, paperGroupName, groupHeaderHeight, groupInset } from './paper-groups.js';
import { groupedConnectionGeometry } from './paper-group-connections.js';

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

export function paperPositions( papers ) {
    return paperGroupLayout( papers ).positions;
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
        candidates.sort(
            ( a, b ) => importanceScore( b ) - importanceScore( a ) || distance( a ) - distance( b ),
        );
        if ( !candidates.length ) continue;
        for ( const connection of pairs.get( pairKey( candidates[ 0 ] ) ) ) primary.add( connection.id );
    }
    return primary;
}

function legendLine( label, width ) {
    return `<p class="line-key-row">
        <svg viewBox="0 0 64 16" aria-hidden="true">
            <path d="M3 8H61" fill="none" stroke="currentColor" stroke-width="${width}" vector-effect="non-scaling-stroke"/>
        </svg>
        <span>${esc( label )}</span>
    </p>`;
}

function lineKey() {
    const types = Object.values( relationTypes )
        .map( ( { label, description } ) => `<dt>${esc( label )}</dt><dd>${esc( description )}</dd>` )
        .join( '' );
    const strengths = importanceLevels
        .map( ( { label, width }, index ) => legendLine( `${index + 1} · ${label}`, width ) )
        .join( '' );
    return `<details class="line-key">
        <summary>Connection legend</summary>
        <dl>${types}</dl>
        <h3>Line width</h3>
        <p>A higher importance score gives the connection a thicker line.</p>
        ${strengths}
    </details>`;
}

function connectionPaths( connection ) {
    const { id, type, from, to } = connection;
    const { color, label } = relationTypes[ type ];
    const name = `${connectionName( connection )} · ${label} · ${importanceText( connection )}`;
    return `<g class="network-edge" data-edge="${esc( id )}" data-type="${esc( type )}"
        data-from="${esc( from )}" data-to="${esc( to )}" style="--relation-color: ${color}">
        <path class="network-wire" stroke-width="${relationWidth( connection )}"/>
        <path class="network-arrow" aria-hidden="true"/>
        <path class="network-hit" tabindex="0" role="button" aria-label="${esc( name )}"/>
    </g>`;
}

function paperCard( paper ) {
    const id = esc( paper.id );
    const keywords = ( paper.keywords || [] ).map( ( word ) => `<li>${esc( word )}</li>` ).join( '' );
    return `<article class="network-card ${esc( paper.tier )}" aria-labelledby="map-paper-${id}"
        id="deck-${id}" data-paper="${id}">
        <header>
            <span><b>${id}</b><span>${esc( paper.year )}</span></span>
            <button class="expand-button" data-expand-paper="${id}" title="Open the three reading views"
                aria-label="Open ${id} in three reading views">${expandIcon}</button>
        </header>
        <h3 class="network-card-heading">
            <button id="map-paper-${id}" class="network-title" data-read-paper="${id}" title="${esc( paper.title )}">
                ${esc( paper.title )}
            </button>
        </h3>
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
    return `<button type="button" data-relation-type="${id}" aria-pressed="true" title="${esc( description )}"
        style="--relation-color: ${color}"><i aria-hidden="true"></i>${esc( label )}</button>`;
}

export function networkPage( data, query = '', secondary = true ) {
    const search = query.trim().toLowerCase();
    const papers = data.papers.filter( ( paper ) => {
        if ( !secondary && paper.tier !== 'core' ) return false;
        const fields = [
            paper.id,
            paper.title,
            paper.shortTitle,
            paperGroupName( paper ),
            paper.doi,
            ...paper.authors,
            ...( paper.keywords || [] ),
        ];
        return !search || fields.join( ' ' ).toLowerCase().includes( search );
    } );
    const byId = new Map( papers.map( ( paper ) => [ paper.id, paper ] ) );
    const ids = new Set( byId.keys() );
    const lines = paperConnections( data )
        .filter( ( { from, to } ) => ids.has( from ) && ids.has( to ) )
        .map( connectionPaths )
        .join( '' );
    const groups = paperGroupLayout( data.papers )
        .groups.map( ( group, index ) => {
            const members = group.paperIds.filter( ( id ) => ids.has( id ) );
            if ( !members.length ) return '';
            return `<section class="paper-group" data-group="${esc( group.name )}" aria-labelledby="group-title-${index}">
            <h2 class="paper-group-heading">
                <button type="button" aria-expanded="true" aria-controls="group-papers-${index}">
                    <span id="group-title-${index}">${esc( group.name )}</span>
                    <span class="group-count">${members.length} ${members.length === 1 ? 'paper' : 'papers'}</span>
                </button>
            </h2>
            <div class="group-papers" id="group-papers-${index}">
                ${members.map( ( id ) => paperCard( byId.get( id ) ) ).join( '' )}
            </div>
        </section>`;
        } )
        .join( '' );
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

    return `<section class="network-shell" aria-labelledby="network-heading">
        <h1 id="network-heading" class="sr-only">Nonlocal diffusion literature</h1>
        <div class="network-guide-content" hidden>
            <div class="network-selects">
                <label>Paper scope
                    <select class="paper-scope">
                        <option value="core" ${secondary ? '' : 'selected'}>Core (${coreCount})</option>
                        <option value="all" ${secondary ? 'selected' : ''}>All (${data.papers.length})</option>
                    </select>
                </label>
                <label>Locate a paper
                    <select class="paper-locator">
                        <option value="">Choose a paper</option>
                        ${options}
                    </select>
                </label>
            </div>
            <h3>Explore the map</h3>
            <p>The atlas includes ${data.papers.length} papers and ${citationCount} citations.
                Each group contains papers from one research area. Core papers have a thicker green border in the overview.</p>
            <ul>
                <li>Select a group title to fold or expand its papers.</li>
                <li>Select a paper title to read its results and evidence.</li>
                <li>Select Connections on a paper to see its links.</li>
                <li>Select a line to inspect its sources.</li>
                <li>Drag the canvas to move it. Use + or − to zoom.</li>
                <li>With keyboard focus on the canvas, use the arrow keys to move.
                    Press Home to fit the visible papers.</li>
            </ul>
            <h3>Connection types</h3>
            <p>Select a type to hide or show its lines.</p>
            <div class="network-legend" role="group" aria-label="Filter connection types">${filters}</div>
            ${lineKey()}
        </div>
        <div class="network-controls" role="group" aria-label="Map controls">
            <button data-net-action="out" aria-label="Zoom out" title="Zoom out">−</button>
            <output class="network-scale" aria-label="Zoom level"></output>
            <button data-net-action="in" aria-label="Zoom in" title="Zoom in">+</button>
            <button data-net-action="fit">Fit all</button>
            <button data-net-action="clear" hidden>Clear focus</button>
        </div>
        <div class="network-viewport" data-query="${esc( query )}" tabindex="0" role="region"
            aria-label="Paper canvas. Use the arrow keys to pan and plus or minus to zoom.">
            <div class="network-world">
                <svg class="network-lines" width="100%" height="100%" role="group" aria-label="Connections between papers">
                    <defs><clipPath id="network-label-gaps"><path clip-rule="evenodd"/></clipPath></defs>
                    <g class="paper-group-frames" clip-path="url(#network-label-gaps)" aria-hidden="true"></g>
                    ${lines}
                </svg>
                ${groups}
            </div>
        </div>
        ${empty}
        <div class="network-tooltip" role="tooltip" hidden></div>
    </section>`;
}

function setBox( element, { x, y, w, h } ) {
    element.style.left = x + 'px';
    element.style.top = y + 'px';
    element.style.width = w + 'px';
    element.style.height = h + 'px';
}

function rectanglePath( x, y, w, h ) {
    return `M${x},${y}h${w}v${h}h${-w}Z`;
}

export function mountNetwork(
    root,
    data,
    memory,
    { openPaper, openConnection, setScope, guideHost },
) {
    const viewport = root.querySelector( '.network-viewport' );
    const world = root.querySelector( '.network-world' );
    const tip = root.querySelector( '.network-tooltip' );
    const cards = [ ...root.querySelectorAll( '.network-card' ) ];
    const cardsById = new Map( cards.map( ( card ) => [ card.dataset.paper, card ] ) );
    const groupElements = new Map(
        [ ...root.querySelectorAll( '.paper-group' ) ].map( ( element ) => [
            element.dataset.group,
            element,
        ] ),
    );
    const query = viewport.dataset.query;
    // Search results open their groups without changing the folds on the unfiltered map.
    const folded = query ? new Set() : ( memory.foldedGroups ??= new Set() );
    const landscape = paperGroupLayout( data.papers );
    const ids = new Set( cardsById.keys() );
    let layout;
    let portrait;
    let frameBoxes;
    let labelBoxes;
    let drawnPositions;
    let representatives;
    let geometryZoom;

    function placeGroups() {
        frameBoxes = [];
        labelBoxes = [];
        const outlines = [];
        drawnPositions = new Map();
        representatives = new Map();
        for ( const group of layout.groups ) {
            const members = group.paperIds.filter( ( id ) => ids.has( id ) );
            if ( !members.length ) continue;
            const bounds = boundsOf( members.map( ( id ) => layout.positions.get( id ) ) );
            const closed = folded.has( group.name );
            const frame = {
                x: bounds.x - groupInset,
                y: bounds.y - groupHeaderHeight,
                w: closed ? Math.min( 720, bounds.w + 2 * groupInset ) : bounds.w + 2 * groupInset,
                h: groupHeaderHeight + groupInset + ( closed ? 0 : bounds.h ),
            };
            frameBoxes.push( frame );

            const element = groupElements.get( group.name );
            if ( element ) {
                setBox( element, frame );
                element.classList.toggle( 'folded', closed );
                const button = element.querySelector( '.paper-group-heading button' );
                button.setAttribute( 'aria-expanded', String( !closed ) );
                element.querySelector( '.group-papers' ).hidden = closed;
                if ( closed ) {
                    // Keep connections to the frame clear of wrapped titles and paper counts.
                    frame.h = Math.max( frame.h, button.offsetHeight + 2 * groupInset );
                    element.style.height = frame.h + 'px';
                }
                const inset = closed ? 0 : 19;
                outlines.push( `<rect x="${frame.x}" y="${frame.y + inset}" width="${frame.w}"
                    height="${frame.h - inset}" rx="19" class="${closed ? 'folded' : ''}"/>` );
            }
            // Group objects and paper IDs are distinct keys, even when their names coincide.
            if ( closed ) drawnPositions.set( group, frame );
            for ( const id of members ) {
                representatives.set( id, closed ? group : id );
                if ( closed ) continue;
                const box = layout.positions.get( id );
                drawnPositions.set( id, box );
                setBox( cardsById.get( id ), { ...box, x: box.x - frame.x, y: box.y - frame.y } );
            }
        }
        if ( outlines.length ) {
            root.querySelector( '.paper-group-frames' ).innerHTML = outlines.join( '' );
            const worldRect = world.getBoundingClientRect();
            const scale = worldRect.width / world.offsetWidth;
            const worldBox = ( rect ) => ( {
                x: ( rect.left - worldRect.left ) / scale,
                y: ( rect.top - worldRect.top ) / scale,
                w: rect.width / scale,
                h: rect.height / scale,
            } );
            const labelCutouts = [];
            const titleRange = document.createRange();
            for ( const [ name, element ] of groupElements ) {
                const button = element.querySelector( '.paper-group-heading button' );
                const box = worldBox( button.getBoundingClientRect() );
                labelCutouts.push( rectanglePath( box.x, box.y, box.w, box.h ) );
                // The folded frame already protects its title and paper count.
                if ( folded.has( name ) ) continue;
                titleRange.selectNodeContents( button.firstElementChild );
                for ( const rect of titleRange.getClientRects() ) labelBoxes.push( worldBox( rect ) );
            }
            const { x, y, w, h } = boundsOf( frameBoxes );
            // Leave room for the stroke on the outside of each frame.
            const outer = rectanglePath( x - 2, y - 2, w + 4, h + 4 );
            root.querySelector( '#network-label-gaps path' ).setAttribute(
                'd',
                [ outer, ...labelCutouts ].join( ' ' ),
            );
        }
        geometryZoom = null;
    }

    function placeCards( w, h ) {
        const usePortrait = w < 700 && w < h;
        if ( portrait === usePortrait ) return false;
        portrait = usePortrait;
        layout = portrait ? paperGroupLayout( data.papers, true ) : landscape;
        const bounds = boundsOf( layout.groups );
        world.style.width = bounds.x + bounds.w + groupInset + 'px';
        world.style.height = bounds.y + bounds.h + groupInset + 'px';
        placeGroups();
        return true;
    }
    placeCards( viewport.clientWidth, viewport.clientHeight );
    const paperKey = [ ...ids ].sort().join( '|' );
    const changedScope = memory.paperKey !== paperKey;
    const connections = paperConnections( data ).filter( ( r ) => ids.has( r.from ) && ids.has( r.to ) );
    const nodes = new Map(
        [ ...root.querySelectorAll( '.network-edge' ) ].map( ( g ) => [ g.dataset.edge, g ] ),
    );
    const primary = primaryConnections( data, landscape.positions );
    const enabled = new Set( memory.enabled || Object.keys( relationTypes ) );
    let pose = memory.query === query && memory.portrait === portrait ? memory.pose : null;
    let focus = drawnPositions.has( memory.focus ) ? memory.focus : null;
    let drag = null;
    let overview = !!pose && !!memory.overview;
    let savedPose = memory.savedPose;
    let hover = null;
    memory.focus = focus;
    // Routing depends on zoom and the visible papers. Hover and focus only change presentation.
    function updateGeometry() {
        if ( geometryZoom === pose.z ) return;
        const geometry = groupedConnectionGeometry(
            connections,
            drawnPositions,
            representatives,
            pose.z,
            labelBoxes,
            frameBoxes,
        );
        geometryZoom = pose.z;
        for ( const { id } of connections ) {
            const group = nodes.get( id );
            const path = geometry.get( id );
            group.querySelector( '.network-wire' ).setAttribute( 'd', path?.d || '' );
            group.querySelector( '.network-hit' ).setAttribute( 'd', path?.d || '' );
            group.querySelector( '.network-arrow' ).setAttribute( 'd', path?.arrowD || '' );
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
            const internal = representatives.get( r.from ) === representatives.get( r.to );
            const inactive = ( !!focus && !related ) || internal;
            g.style.display = visible.has( r.id ) && !internal ? '' : 'none';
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
        world.classList.toggle( 'overview-cards', pose.z < 0.8 );
        memory.portrait = portrait;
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

    function fitCamera( w = viewport.clientWidth, h = viewport.clientHeight ) {
        const bounds = boundsOf( frameBoxes );
        // Allow space beside the frames for parallel lines and above and below for canvas controls.
        const z = Math.min( 1, Math.max( 1, w - 64 ) / bounds.w, Math.max( 1, h - 120 ) / bounds.h );
        return {
            x: ( w - bounds.w * z ) / 2 - bounds.x * z,
            y: ( h - bounds.h * z ) / 2 - bounds.y * z,
            z,
        };
    }

    function toggleOverview() {
        if ( !overview ) {
            savedPose = { ...pose };
            pose = fitCamera();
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
        const label = `${hit.getAttribute( 'aria-label' )} · ${r.label}`;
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

    for ( const [ name, element ] of groupElements ) {
        element.querySelector( 'button' ).onclick = () => {
            if ( folded.has( name ) ) folded.delete( name );
            else folded.add( name );
            placeGroups();
            if ( focus && !drawnPositions.has( focus ) ) {
                focus = memory.focus = null;
                syncFocus();
            }
            hover = null;
            tip.hidden = true;
            updateEdges();
        };
    }
    bindPaperCards();
    for ( const connection of connections ) bindConnection( connection );

    for ( const b of root.querySelectorAll( '[data-relation-type]' ) ) {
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

    root.querySelector( '.paper-scope' ).onchange = ( e ) => setScope( e.target.value === 'all' );
    root.querySelector( '.paper-locator' ).onchange = ( e ) => {
        const id = e.target.value;
        const b = layout.positions.get( id );
        if ( !b ) return;
        const group = layout.groups.find( ( entry ) => entry.paperIds.includes( id ) );
        if ( folded.delete( group.name ) ) placeGroups();
        overview = false;
        const z = Math.max( 0.9, pose.z );
        pose = {
            x: viewport.clientWidth / 2 - ( b.x + b.w / 2 ) * z,
            y: viewport.clientHeight / 2 - ( b.y + b.h / 2 ) * z,
            z,
        };
        applyCamera();
        e.target.value = '';
        guideHost?.closest( 'dialog' )?.close();
        root.querySelector( '[data-read-paper="' + CSS.escape( id ) + '"]' )?.focus( {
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

    if ( guideHost ) {
        const guide = root.querySelector( '.network-guide-content' );
        guideHost.replaceChildren( guide );
        guide.hidden = false;
        guideHost.hidden = false;
    }

    const canvasListeners = new AbortController();
    document.addEventListener(
        'keydown',
        ( e ) => {
            if ( e.key === 'Escape' ) tip.hidden = true;
        },
        { signal: canvasListeners.signal },
    );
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
        pose = fitCamera();
        overview = true;
        memory.revealScope = false;
    } else if ( changedScope || !pose ) pose = fitCamera();
    applyCamera();
    syncFocus();

    let previousWidth = viewport.clientWidth;
    let previousHeight = viewport.clientHeight;
    const observer = new ResizeObserver( () => {
        const w = viewport.clientWidth;
        const h = viewport.clientHeight;
        if ( !w || !h || ( w === previousWidth && h === previousHeight ) ) return;
        // Keep an untouched full-map view fitted when the viewport changes size.
        const previousFit = fitCamera( previousWidth, previousHeight );
        if ( placeCards( w, h ) ) {
            pose = fitCamera();
            overview = false;
            savedPose = null;
        } else if (
            overview ||
            ( pose.x === previousFit.x && pose.y === previousFit.y && pose.z === previousFit.z )
        )
            pose = fitCamera();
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
        if ( guideHost ) {
            guideHost.hidden = true;
            guideHost.replaceChildren();
        }
    };
}
