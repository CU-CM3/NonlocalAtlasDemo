import {
    paperConnections,
    relationWidth,
    importanceScore,
    pairKey,
    groupConnections,
    visibleConnections,
} from './paper-relations.js';

import { paperGroupLayout, groupHeaderHeight, groupInset, mapGrid } from './paper-groups.js';
import { bindMapTouch } from './map-touch.js';
import { paperRoadRoutes } from './paper-roads.js';
import { groupRoads, paperRoads } from './connection-roads.js';
import {
    groupedConnectionGeometry,
    groupLinks,
    overviewRoutes,
} from './paper-group-connections.js';

export {
    connectionGeometry,
    crossesBox,
    directionArrow,
    parallelRoute,
    connectionRoute,
} from './map-geometry.js';

export const connectionWidth = relationWidth;

export function paperPositions( papers ) {
    return paperGroupLayout( papers ).positions;
}

// Snap the radius so both edges of a centered dot stay on the grid at every zoom.
export function paperDotSize( zoom ) {
    if ( Math.round( zoom * 100 ) > 18 ) return 0;
    const radius = Math.min( 70, 6 / zoom );
    return 2 * mapGrid * Math.floor( radius / mapGrid );
}

export function paperCardLevel( zoom ) {
    if ( paperDotSize( zoom ) ) return 'dots';
    if ( zoom < 0.65 ) return 'labels';
    return zoom < 0.8 ? 'titles' : 'full';
}

export function dotPositions( positions, size ) {
    const dots = new Map();
    for ( const [ id, box ] of positions ) {
        // Folded groups retain their frame as the connection endpoint.
        dots.set(
            id,
            typeof id === 'string'
                ? {
                      x: box.x + ( box.w - size ) / 2,
                      y: box.y + ( box.h - size ) / 2,
                      w: size,
                      h: size,
                  }
                : box,
        );
    }
    return dots;
}

// A drag toggles each enclosed paper against its state at pointerdown. Moving back
// over a paper or shrinking the rectangle therefore never toggles it twice.
export function rectangleSelection( selected, positions, pose ) {
    const before = new Set( selected );
    const papers = [];
    for ( const [ id, box ] of positions ) {
        if ( typeof id !== 'string' ) continue; // Folded group, not a visible paper.
        const left = pose.x + box.x * pose.z;
        const top = pose.y + box.y * pose.z;
        papers.push( { id, left, top, right: left + box.w * pose.z, bottom: top + box.h * pose.z } );
    }
    return ( rect ) => {
        for ( const { id, left, top, right, bottom } of papers ) {
            const inside =
                !!rect &&
                left >= rect.x &&
                top >= rect.y &&
                right <= rect.x + rect.w &&
                bottom <= rect.y + rect.h;
            if ( before.has( id ) !== inside ) selected.add( id );
            else selected.delete( id );
        }
    };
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

// Try different numbers of rows (or columns on a phone) and keep the largest readable cards.
export function subgraphLayout( papers, width, height ) {
    let best;
    let scale = -Infinity;
    const limit = Math.max( 1, Math.ceil( Math.sqrt( papers.length ) ) );
    for ( let span = 1; span <= limit; span++ ) {
        const layout = paperGroupLayout( papers, width < height, span );
        const bounds = boundsOf( layout.groups );
        const fit = Math.min(
            Math.max( 1, width - 64 ) / bounds.w,
            Math.max( 1, height - 152 ) / bounds.h,
        );
        if ( fit > scale ) {
            best = layout;
            scale = fit;
        }
    }
    return best;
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
            ( { from, to } ) => from === paper.id || to === paper.id,
        );
        const linksToCore = ( { from, to } ) => Number( core.has( from ) || core.has( to ) );
        candidates.sort(
            ( a, b ) =>
                linksToCore( b ) - linksToCore( a ) ||
                importanceScore( b ) - importanceScore( a ) ||
                distance( a ) - distance( b ),
        );
        if ( !candidates.length ) continue;
        for ( const connection of pairs.get( pairKey( candidates[ 0 ] ) ) ) primary.add( connection.id );
    }
    return primary;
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
    {
        openConnection,
        enabled,
        showGroupLinks,
        showRoads,
        useBundledLines = () => true,
        showCards,
        showPaperLinks,
        subgraph,
        selectionLinks,
        getSelection,
    },
) {
    const viewport = root.querySelector( '.network-viewport' );
    const rectangle = root.querySelector( '.selection-rectangle' );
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
    let routes;
    let geometryZoom;

    function placeGroups() {
        // Measure the unscaled headings for the individual paper routes.
        if ( showGroupLinks ) world.style.setProperty( '--heading-scale', 1 );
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
                name: group.name,
                paperIds: members,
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
                    const titleHeight = Math.ceil( button.offsetHeight / mapGrid ) * mapGrid;
                    frame.h = Math.max( frame.h, titleHeight + 2 * groupInset );
                    element.style.height = frame.h + 'px';
                }
                const inset = closed ? 0 : 20;
                frame.inset = inset;
                outlines.push( `<rect data-tone="${element.dataset.tone}" x="${frame.x}" y="${frame.y + inset}" width="${frame.w}"
                    height="${frame.h - inset}" rx="20" class="${closed ? 'folded' : ''}"/>` );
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
        root.querySelector( '.paper-group-frames' ).innerHTML = outlines.join( '' );
        if ( outlines.length ) {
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
                if ( showGroupLinks ) {
                    const widthFit = ( element.offsetWidth - 40 ) / box.w;
                    const fit = Math.min( widthFit, ( groupHeaderHeight - 8 ) / ( box.h - 8 ) );
                    button.style.setProperty( '--heading-fit', fit );
                    button.style.setProperty( '--dot-heading-fit', Math.min( widthFit, 1.5 * fit ) );
                }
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
        routes = null;
    }

    function placeCards( w, h ) {
        const usePortrait = ( !!subgraph || w < 700 ) && w < h;
        if ( portrait === usePortrait ) return false;
        portrait = usePortrait;
        layout = subgraph
            ? subgraphLayout( subgraph, w, h )
            : portrait
              ? paperGroupLayout( data.papers, true )
              : landscape;
        const bounds = boundsOf( layout.groups );
        world.style.width = bounds.x + bounds.w + groupInset + 'px';
        world.style.height = bounds.y + bounds.h + groupInset + 'px';
        placeGroups();
        return true;
    }
    const paperKey = [ ...ids ].sort().join( '|' );
    const changedScope = memory.paperKey !== paperKey;
    // A search can unmount the map while the device rotates. Restore the old layout first.
    const restore = memory.pose && memory.query === query && !changedScope && !memory.revealScope;
    let previousWidth = ( restore && memory.viewport?.width ) || viewport.clientWidth;
    let previousHeight = ( restore && memory.viewport?.height ) || viewport.clientHeight;
    placeCards( previousWidth, previousHeight );
    const connections = paperConnections( data ).filter( ( r ) => ids.has( r.from ) && ids.has( r.to ) );
    const nodes = new Map();
    let primary;
    let pose = memory.query === query && memory.portrait === portrait ? memory.pose : null;
    let focus = drawnPositions.has( memory.focus ) ? memory.focus : null;
    let drag = null;
    let overview = !!pose && !!memory.overview;
    let savedView = memory.savedView;
    let cardPose = restore ? memory.cardPose : null;
    let hover = null;
    let dotSize = 0;
    let grouped = false;
    memory.focus = focus;
    const routed = new Set();
    function updateGeometry( visible ) {
        if ( geometryZoom !== pose.z ) routed.clear();
        geometryZoom = pose.z;
        const missing = new Set( [ ...visible ].filter( ( id ) => !routed.has( id ) ) );
        if ( !missing.size ) return;
        const geometry = groupedConnectionGeometry(
            connections,
            dotSize ? dotPositions( drawnPositions, dotSize ) : drawnPositions,
            representatives,
            pose.z,
            labelBoxes,
            frameBoxes,
            missing,
        );
        for ( const [ id, path ] of geometry ) {
            routed.add( id );
            const group = nodes.get( id );
            group.querySelector( '.network-wire' ).setAttribute( 'd', path.d );
            group.querySelector( '.network-hit' ).setAttribute( 'd', path.d );
            group.querySelector( '.network-arrow' ).setAttribute( 'd', path.arrowD );
        }
    }

    function updateEdges() {
        const bundled = showRoads && useBundledLines();
        const choosing = !!selectionLinks && !subgraph;
        const overviewLinks = showGroupLinks && !selectionLinks && !focus && pose.z <= 0.4;
        const pairs = overviewLinks ? groupLinks( frameBoxes, connections, enabled ) : [];
        if ( grouped || overviewLinks ) {
            grouped = pairs.length > 0 || ( !!overviewLinks && !!dotSize );
            const overview = overviewRoutes( frameBoxes, pairs, pose.z, portrait );
            if ( grouped && bundled ) {
                const { roads, counts } = groupRoads( overview, frameBoxes, pose.z );
                showRoads( roads );
                showGroupLinks( counts );
            } else showGroupLinks( overview );
        }
        // Keep the group labels legible while showing individual links at small scales.
        world.classList.toggle( 'group-overview', grouped || ( !!selectionLinks && pose.z <= 0.4 ) );
        world.style.setProperty( '--heading-scale', 0.4 / pose.z );
        const active = !choosing && ( focus || ( !grouped && hover ) );
        cards.forEach( ( c ) => c.classList.toggle( 'chosen', c.dataset.paper === active ) );
        showPaperLinks?.( !grouped && !bundled );
        // Vue removes the original paths in both the overview and the bundled view.
        if ( bundled || ( grouped && showPaperLinks ) ) {
            nodes.clear();
            routed.clear();
            if ( grouped ) return;
        }
        // Include every permitted link in the selection, even those omitted in the overview.
        let visible = grouped ? new Set() : selectionLinks;
        if ( !visible ) {
            primary ??= primaryConnections( data, landscape.positions );
            visible = new Set(
                visibleConnections( connections, primary, enabled, active )
                    .filter( ( { from, to } ) => representatives.get( from ) !== representatives.get( to ) )
                    .map( ( { id } ) => id ),
            );
        }
        if ( bundled ) {
            // Reuse the street layout across changes to zoom, focus and filters.
            routes ??= paperRoadRoutes( drawnPositions, representatives, frameBoxes, connections );
            const included = routes.filter(
                ( { link } ) =>
                    visible.has( link.id ) &&
                    ( !focus || choosing || link.from === focus || link.to === focus ),
            );
            const dots = dotSize ? dotPositions( drawnPositions, dotSize ) : null;
            showRoads( paperRoads( included, pose.z, dots ), active );
            return;
        }
        if ( !nodes.size ) {
            for ( const edge of root.querySelectorAll( '.network-edge' ) )
                nodes.set( edge.dataset.edge, edge );
            if ( !nodes.size ) return;
            for ( const connection of connections ) bindConnection( connection );
        }
        updateGeometry( visible );
        for ( const r of connections ) {
            const g = nodes.get( r.id );
            const hit = g.querySelector( '.network-hit' );
            const related = active && ( r.from === active || r.to === active );
            const internal = representatives.get( r.from ) === representatives.get( r.to );
            const inactive = choosing || grouped || ( !!focus && !related ) || internal;
            g.style.display = visible.has( r.id ) && !internal ? '' : 'none';
            g.classList.toggle( 'highlighted', !!related );
            g.classList.toggle( 'faded', !!active && !related );
            g.classList.toggle( 'inactive', inactive );
            hit.setAttribute( 'tabindex', inactive ? '-1' : '0' );
            hit.setAttribute( 'aria-disabled', String( inactive ) );
        }
    }

    function paintTransform() {
        world.style.transform = `translate(${pose.x}px, ${pose.y}px) scale(${pose.z})`;
    }

    function applyCamera() {
        paintTransform();
        dotSize = paperDotSize( pose.z );
        world.style.setProperty( '--map-unit', 1 / pose.z + 'px' );
        world.style.setProperty( '--dot-size', dotSize + 'px' );
        if ( dotSize ) {
            const hitRadius = Math.min( 180, Math.ceil( 14 / pose.z / mapGrid ) * mapGrid );
            world.style.setProperty( '--dot-target', 2 * hitRadius + 'px' );
        }
        world.classList.toggle( 'dot-cards', !!dotSize );
        const level = paperCardLevel( pose.z );
        if ( !dotSize ) cardPose = null;
        showCards?.( level, overview );
        root.querySelector( '.network-scale' ).value = Math.round( pose.z * 100 ) + '%';
        world.classList.toggle( 'overview-cards', level !== 'full' );
        world.classList.toggle( 'compact-cards', level === 'labels' || level === 'dots' );
        world.classList.toggle( 'small-cards', pose.z < 0.28 );
        memory.portrait = portrait;
        memory.pose = { ...pose };
        memory.query = query;
        memory.paperKey = paperKey;
        memory.overview = overview;
        memory.savedView = savedView;
        tip.hidden = true;
        updateEdges();
    }

    function fitCamera( w = viewport.clientWidth, h = viewport.clientHeight, maxZoom = 1 ) {
        const bounds = boundsOf( frameBoxes );
        // Allow space beside the frames for parallel lines and above and below for canvas controls.
        const routes = !subgraph && frameBoxes.length > 2;
        const z = Math.min(
            maxZoom,
            Math.max( 1, w - ( portrait && routes ? 112 : 64 ) ) / bounds.w,
            Math.max( 1, h - ( !portrait && routes ? 212 : 152 ) ) / bounds.h,
        );
        return {
            x: ( w - bounds.w * z ) / 2 - bounds.x * z,
            y: ( h - bounds.h * z ) / 2 - bounds.y * z,
            z,
        };
    }

    function centerCamera( box, maxZoom ) {
        const w = viewport.clientWidth;
        const h = viewport.clientHeight;
        const z = Math.min( maxZoom, Math.max( 1, w - 32 ) / box.w, Math.max( 1, h - 128 ) / box.h );
        return {
            x: w / 2 - ( box.x + box.w / 2 ) * z,
            y: h / 2 - ( box.y + box.h / 2 ) * z,
            z,
        };
    }

    function reflow( w, h, foldChanged = false ) {
        const previousFit = fitCamera( previousWidth, previousHeight );
        const dotFit = fitCamera( previousWidth, previousHeight, 0.18 );
        const previousPositions = drawnPositions;
        const rotated = placeCards( w, h );
        if ( !rotated && foldChanged ) placeGroups();

        function adapt( view, preferred, dots = false ) {
            if ( !view ) return null;
            const matches = ( fit ) => view.x === fit.x && view.y === fit.y && view.z === fit.z;
            if ( dots && matches( dotFit ) ) return fitCamera( w, h, 0.18 );
            if ( matches( previousFit ) ) return fitCamera( w, h );
            if ( !rotated && !foldChanged )
                return {
                    ...view,
                    x: view.x + ( w - previousWidth ) / 2,
                    y: view.y + ( h - previousHeight ) / 2,
                };

            // Follow the selected paper, or the paper closest to the old viewport center.
            let anchor;
            let distance = Infinity;
            for ( const [ key, box ] of previousPositions ) {
                const id =
                    typeof key === 'string'
                        ? key
                        : box.paperIds.includes( view.foldedPaper )
                          ? view.foldedPaper
                          : box.paperIds[ 0 ];
                const x = view.x + ( box.x + box.w / 2 ) * view.z;
                const y = view.y + ( box.y + box.h / 2 ) * view.z;
                if (
                    id === preferred &&
                    x >= 0 &&
                    x <= previousWidth &&
                    y >= 0 &&
                    y <= previousHeight
                ) {
                    anchor = id;
                    break;
                }
                const d = Math.hypot( x - previousWidth / 2, y - previousHeight / 2 );
                if ( d < distance ) {
                    distance = d;
                    anchor = id;
                }
            }
            const next = drawnPositions.get( representatives.get( anchor ) );
            if ( !next ) return fitCamera( w, h );
            if ( !rotated && previousPositions.get( anchor ) === next ) return view;
            const centered = centerCamera( next, view.z );
            // A folded frame can represent many papers. Remember which one to return to.
            if ( next.paperIds ) centered.foldedPaper = anchor;
            return centered;
        }

        const selected = document.activeElement?.closest?.( '[data-paper]' )?.dataset.paper;
        pose = adapt( pose, selected || focus, !!cardPose && !overview );
        cardPose = adapt( cardPose, focus );
        if ( overview && savedView ) {
            savedView.pose = adapt( savedView.pose, savedView.focus, !!savedView.cardPose );
            savedView.cardPose = adapt( savedView.cardPose, savedView.focus );
        }
        previousWidth = w;
        previousHeight = h;
    }

    function toggleDots() {
        hover = null;
        overview = false;
        if ( !dotSize ) {
            cardPose = { ...pose };
            pose = fitCamera( viewport.clientWidth, viewport.clientHeight, 0.18 );
        } else if ( cardPose && !paperDotSize( cardPose.z ) ) pose = cardPose;
        else return zoomAt( 0.32 / pose.z );
        applyCamera();
    }

    function toggleOverview() {
        if ( !overview ) {
            savedView = { pose: { ...pose }, focus, cardPose };
            cardPose = null;
            pose = fitCamera();
            focus = null;
            overview = true;
        } else {
            pose = savedView?.pose || fitCamera();
            cardPose = savedView?.cardPose;
            focus = drawnPositions.has( savedView?.focus ) ? savedView.focus : null;
            overview = false;
        }
        hover = null;
        syncFocus();
        applyCamera();
    }

    function zoomAt( factor, x = viewport.clientWidth / 2, y = viewport.clientHeight / 2 ) {
        const z = Math.max( Math.min( 0.08, fitCamera().z ), Math.min( 1.6, pose.z * factor ) );
        const k = z / pose.z;
        pose = { x: x - ( x - pose.x ) * k, y: y - ( y - pose.y ) * k, z };
        applyCamera();
    }

    function syncFocus() {
        memory.focus = focus;
        const clear = root.querySelector( '[data-net-action="clear"]' );
        clear.hidden = !focus;
        root.querySelectorAll( '[data-focus-paper]' ).forEach( ( b ) =>
            b.setAttribute( 'aria-pressed', b.dataset.focusPaper === focus ),
        );
    }

    function setFocus( id ) {
        const previous = focus;
        const clear = root.querySelector( '[data-net-action="clear"]' );
        const returnFocus = document.activeElement === clear;
        focus = focus === id ? null : id;
        hover = null;
        tip.hidden = true;
        syncFocus();
        updateEdges();
        if ( returnFocus && !focus ) {
            const card = cardsById.get( previous );
            const selector = pose.z < 0.8 ? '[data-read-paper]' : '[data-focus-paper]';
            ( card?.querySelector( selector ) || viewport ).focus( { preventScroll: true } );
        }
    }

    function showTip( label, target, event ) {
        tip.textContent = label;
        tip.hidden = false;
        const box = root.getBoundingClientRect();
        const rect = target.getBoundingClientRect();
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
    }

    function hoverPaper( id ) {
        hover = id;
        if ( !grouped && ( !selectionLinks || subgraph ) ) updateEdges();
        if ( !dotSize ) return;
        const button = cardsById.get( id )?.querySelector( '[data-read-paper]' );
        if ( button && !drag ) showTip( id + ' · ' + button.getAttribute( 'aria-label' ), button );
        else tip.hidden = true;
    }

    function bindConnection( r ) {
        const g = nodes.get( r.id );
        const hit = g.querySelector( '.network-hit' );
        const label = `${hit.getAttribute( 'aria-label' )} · ${r.label}`;
        const interactive = () => g.style.display !== 'none' && !g.classList.contains( 'inactive' );

        const brief = ( event ) => {
            if ( drag || !interactive() ) {
                tip.hidden = true;
                return;
            }
            showTip( label, hit, event );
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

    function toggleGroup( name ) {
        if ( folded.has( name ) ) folded.delete( name );
        else folded.add( name );
        reflow( viewport.clientWidth, viewport.clientHeight, true );
        if ( focus && !drawnPositions.has( focus ) ) {
            focus = null;
            syncFocus();
        }
        hover = null;
        applyCamera();
    }

    function locatePaper( id ) {
        const b = layout.positions.get( id );
        if ( !b ) return;
        const group = layout.groups.find( ( entry ) => entry.paperIds.includes( id ) );
        if ( folded.delete( group.name ) ) placeGroups();
        overview = false;
        if ( focus !== id ) focus = null;
        hover = null;
        syncFocus();
        pose = centerCamera( b, Math.max( 1, pose.z ) );
        applyCamera();
        cardsById.get( id )?.querySelector( '[data-read-paper]' )?.focus( { preventScroll: true } );
    }

    const canvasListeners = new AbortController();
    function updateRectangle( event ) {
        const { x, y, bounds, preview } = drag;
        const endX = Math.max( 0, Math.min( bounds.width, event.clientX - bounds.left ) );
        const endY = Math.max( 0, Math.min( bounds.height, event.clientY - bounds.top ) );
        const w = Math.abs( endX - x );
        const h = Math.abs( endY - y );
        if ( rectangle.hidden && Math.hypot( w, h ) < 8 ) return;
        const box = { x: Math.min( x, endX ), y: Math.min( y, endY ), w, h };
        rectangle.hidden = false;
        setBox( rectangle, box );
        preview( box );
    }

    function endDrag( commit = false ) {
        if ( !drag ) return;
        if ( drag.preview ) {
            if ( !commit ) drag.preview( null );
            rectangle.hidden = true;
        }
        drag = null;
        viewport.classList.remove( 'dragging' );
    }

    document.addEventListener(
        'keydown',
        ( e ) => {
            if ( e.key !== 'Escape' ) return;
            tip.hidden = true;
            if ( !drag?.preview ) return;
            // Escape during a drag restores the draft without leaving Select papers.
            e.preventDefault();
            e.stopPropagation();
            endDrag();
        },
        { capture: true, signal: canvasListeners.signal },
    );
    document.defaultView?.addEventListener( 'blur', () => endDrag(), {
        signal: canvasListeners.signal,
    } );
    document.addEventListener( 'visibilitychange', () => endDrag(), {
        signal: canvasListeners.signal,
    } );
    function panBy( dx, dy ) {
        pose.x += dx;
        pose.y += dy;
        paintTransform();
        memory.pose = { ...pose };
        tip.hidden = true;
    }

    function bindCanvasGestures() {
        bindMapTouch( viewport, {
            panBy,
            zoomAt,
            dragBy( dx, dy ) {
                if ( !drag?.preview ) panBy( dx, dy );
            },
            signal: canvasListeners.signal,
        } );
        viewport.onpointerdown = ( e ) => {
            // Leave capture with the touch handler when a second finger starts a pinch.
            if ( e.pointerType === 'touch' && !e.isPrimary ) {
                endDrag();
                return;
            }
            if (
                e.button !== 0 ||
                drag ||
                e.target.closest(
                    'button, a, select, input, .network-card, .network-hit, .group-link',
                )
            )
                return;
            const selected = !e.shiftKey && getSelection?.();
            if ( selected ) {
                e.preventDefault();
                viewport.focus( { preventScroll: true } );
                const bounds = viewport.getBoundingClientRect();
                const positions = dotSize ? dotPositions( drawnPositions, dotSize ) : drawnPositions;
                drag = {
                    x: e.clientX - bounds.left,
                    y: e.clientY - bounds.top,
                    id: e.pointerId,
                    bounds,
                    preview: rectangleSelection( selected, positions, pose ),
                };
            } else {
                if ( e.pointerType === 'touch' ) return;
                drag = { x: e.clientX, y: e.clientY, id: e.pointerId };
                viewport.classList.add( 'dragging' );
            }
            viewport.setPointerCapture( e.pointerId );
            tip.hidden = true;
        };
        viewport.onpointermove = ( e ) => {
            if ( !drag || drag.id !== e.pointerId ) return;
            if ( drag.preview ) return updateRectangle( e );
            panBy( e.clientX - drag.x, e.clientY - drag.y );
            drag.x = e.clientX;
            drag.y = e.clientY;
        };

        viewport.onpointerup = ( e ) => {
            if ( !drag || e.pointerId !== drag.id ) return;
            if ( drag.preview ) updateRectangle( e );
            endDrag( true );
        };
        viewport.onpointercancel = viewport.onlostpointercapture = ( e ) => {
            if ( e.pointerId === drag?.id && e.target === viewport ) endDrag();
        };
        viewport.addEventListener(
            'wheel',
            ( e ) => {
                if ( drag?.preview ) return e.preventDefault();
                if ( e.ctrlKey || e.metaKey ) {
                    e.preventDefault();
                    const r = viewport.getBoundingClientRect();
                    zoomAt( e.deltaY > 0 ? 0.9 : 1.1, e.clientX - r.left, e.clientY - r.top );
                } else {
                    e.preventDefault();
                    panBy( -e.deltaX, -e.deltaY );
                }
            },
            { passive: false, signal: canvasListeners.signal },
        );

        // Bring keyboard-focused controls into the transformed canvas without changing zoom.
        viewport.addEventListener(
            'focusin',
            ( e ) => {
                if ( e.target === viewport || !e.target.matches( ':focus-visible' ) ) return;
                // Returning from an article can restore focus before ResizeObserver runs.
                resize();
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
            if ( drag?.preview ) return;
            if ( e.target !== viewport || e.ctrlKey || e.metaKey || e.altKey ) return;
            if ( [ 'ArrowLeft', 'ArrowRight', 'ArrowUp', 'ArrowDown' ].includes( e.key ) ) {
                e.preventDefault();
                panBy(
                    e.key === 'ArrowLeft' ? 70 : e.key === 'ArrowRight' ? -70 : 0,
                    e.key === 'ArrowUp' ? 70 : e.key === 'ArrowDown' ? -70 : 0,
                );
            }
            if ( e.key === '+' || e.key === '=' ) zoomAt( 1.2 );
            if ( e.key === '-' ) zoomAt( 1 / 1.2 );
            if ( e.key === 'Home' ) {
                e.preventDefault();
                pose = fitCamera();
                overview = false;
                focus = null;
                syncFocus();
                applyCamera();
            }
        };
    }

    bindCanvasGestures();

    if ( memory.revealScope ) {
        if ( !overview ) savedView = { pose: pose || fitCamera(), focus };
        focus = null;
        pose = fitCamera();
        overview = true;
        memory.revealScope = false;
    } else if ( changedScope || !pose ) pose = fitCamera();
    applyCamera();
    syncFocus();

    function resize() {
        const w = viewport.clientWidth;
        const h = viewport.clientHeight;
        if ( !w || !h || ( w === previousWidth && h === previousHeight ) ) return;
        endDrag();
        reflow( w, h );
        applyCamera();
    }
    const observer = new ResizeObserver( resize );
    observer.observe( viewport );
    return {
        setFocus,
        clearFocus: () => setFocus( focus ),
        hoverPaper,
        toggleGroup,
        locatePaper,
        toggleOverview,
        toggleDots,
        setSelectionLinks( links ) {
            if ( links === selectionLinks ) return;
            selectionLinks = links;
            hover = null;
            tip.hidden = true;
            updateEdges();
        },
        refreshEdges: updateEdges,
        zoomAt,
        refreshFilters() {
            hover = null;
            tip.hidden = true;
            updateEdges();
        },
        dispose() {
            endDrag();
            memory.viewport = { width: previousWidth, height: previousHeight };
            memory.cardPose = cardPose;
            observer.disconnect();
            canvasListeners.abort();
        },
    };
}
