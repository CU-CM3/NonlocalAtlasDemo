import {
    paperConnections,
    relationWidth,
    importanceScore,
    pairKey,
    groupConnections,
    visibleConnections,
} from './paper-relations.js';

import { paperGroupLayout, groupHeaderHeight, groupInset } from './paper-groups.js';
import { bindMapTouch } from './map-touch.js';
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

export function mountNetwork( root, data, memory, { openConnection, enabled, showGroupLinks } ) {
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
                    frame.h = Math.max( frame.h, button.offsetHeight + 2 * groupInset );
                    element.style.height = frame.h + 'px';
                }
                const inset = closed ? 0 : 19;
                frame.inset = inset;
                outlines.push( `<rect data-tone="${element.dataset.tone}" x="${frame.x}" y="${frame.y + inset}" width="${frame.w}"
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
                    const fit = Math.min(
                        ( element.offsetWidth - 40 ) / box.w,
                        ( groupHeaderHeight - 8 ) / ( box.h - 8 ),
                    );
                    button.style.setProperty( '--heading-fit', fit );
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
    let pose = memory.query === query && memory.portrait === portrait ? memory.pose : null;
    let focus = drawnPositions.has( memory.focus ) ? memory.focus : null;
    let drag = null;
    let overview = !!pose && !!memory.overview;
    let savedView = memory.savedView;
    let hover = null;
    let grouped = world.classList.contains( 'group-overview' );
    memory.focus = focus;
    const routed = new Set();
    function updateGeometry( visible ) {
        if ( geometryZoom !== pose.z ) routed.clear();
        geometryZoom = pose.z;
        const missing = new Set( [ ...visible ].filter( ( id ) => !routed.has( id ) ) );
        if ( !missing.size ) return;
        const geometry = groupedConnectionGeometry(
            connections,
            drawnPositions,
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
        const pairs =
            showGroupLinks && !focus && pose.z <= 0.4
                ? groupLinks( frameBoxes, connections, enabled )
                : [];
        if ( grouped || pairs.length ) {
            grouped = pairs.length > 0;
            world.classList.toggle( 'group-overview', grouped );
            world.style.setProperty( '--map-unit', 1 / pose.z + 'px' );
            world.style.setProperty( '--heading-scale', 0.4 / pose.z );
            showGroupLinks( overviewRoutes( frameBoxes, pairs, pose.z, portrait ) );
        }
        const active = focus || ( !grouped && hover );
        const visible = new Set(
            grouped
                ? []
                : visibleConnections( connections, primary, enabled, active )
                      .filter(
                          ( { from, to } ) => representatives.get( from ) !== representatives.get( to ),
                      )
                      .map( ( { id } ) => id ),
        );
        updateGeometry( visible );
        for ( const r of connections ) {
            const g = nodes.get( r.id );
            const hit = g.querySelector( '.network-hit' );
            const related = active && ( r.from === active || r.to === active );
            const internal = representatives.get( r.from ) === representatives.get( r.to );
            const inactive = grouped || ( !!focus && !related ) || internal;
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
        world.classList.toggle( 'compact-cards', pose.z < 0.65 );
        world.classList.toggle( 'small-cards', pose.z < 0.28 );
        memory.portrait = portrait;
        memory.pose = { ...pose };
        memory.query = query;
        memory.paperKey = paperKey;
        memory.overview = overview;
        memory.savedView = savedView;
        root.querySelector( '[data-net-action="fit"]' ).textContent = overview
            ? 'Return to view'
            : 'Fit all';
        tip.hidden = true;
        updateEdges();
    }

    function fitCamera( w = viewport.clientWidth, h = viewport.clientHeight ) {
        const bounds = boundsOf( frameBoxes );
        // Allow space beside the frames for parallel lines and above and below for canvas controls.
        const routes = frameBoxes.length > 2;
        const z = Math.min(
            1,
            Math.max( 1, w - ( portrait && routes ? 112 : 64 ) ) / bounds.w,
            Math.max( 1, h - ( !portrait && routes ? 212 : 152 ) ) / bounds.h,
        );
        return {
            x: ( w - bounds.w * z ) / 2 - bounds.x * z,
            y: ( h - bounds.h * z ) / 2 - bounds.y * z,
            z,
        };
    }

    function toggleOverview() {
        if ( !overview ) {
            savedView = { pose: { ...pose }, focus };
            pose = fitCamera();
            focus = null;
            overview = true;
        } else {
            pose = savedView?.pose || fitCamera();
            focus = drawnPositions.has( savedView?.focus ) ? savedView.focus : null;
            overview = false;
        }
        hover = null;
        syncFocus();
        applyCamera();
    }

    function zoomAt( factor, x = viewport.clientWidth / 2, y = viewport.clientHeight / 2 ) {
        const z = Math.max( Math.min( 0.15, fitCamera().z ), Math.min( 1.6, pose.z * factor ) );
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

    function hoverPaper( id ) {
        hover = id;
        if ( !grouped ) updateEdges();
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
            const box = root.getBoundingClientRect();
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

    for ( const connection of connections ) bindConnection( connection );

    function toggleGroup( name ) {
        if ( folded.has( name ) ) folded.delete( name );
        else folded.add( name );
        placeGroups();
        if ( focus && !drawnPositions.has( focus ) ) {
            focus = null;
            syncFocus();
        }
        hover = null;
        tip.hidden = true;
        updateEdges();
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
        const z = Math.min(
            Math.max( 1, pose.z ),
            Math.max( 1, viewport.clientWidth - 32 ) / b.w,
            Math.max( 1, viewport.clientHeight - 128 ) / b.h,
        );
        pose = {
            x: viewport.clientWidth / 2 - ( b.x + b.w / 2 ) * z,
            y: viewport.clientHeight / 2 - ( b.y + b.h / 2 ) * z,
            z,
        };
        applyCamera();
        cardsById.get( id )?.querySelector( '[data-read-paper]' )?.focus( { preventScroll: true } );
    }

    const canvasListeners = new AbortController();
    document.addEventListener(
        'keydown',
        ( e ) => {
            if ( e.key === 'Escape' ) tip.hidden = true;
        },
        { signal: canvasListeners.signal },
    );
    function panBy( dx, dy ) {
        pose.x += dx;
        pose.y += dy;
        paintTransform();
        memory.pose = { ...pose };
        tip.hidden = true;
    }

    function bindCanvasGestures() {
        bindMapTouch( viewport, { panBy, zoomAt, signal: canvasListeners.signal } );
        viewport.onpointerdown = ( e ) => {
            if (
                e.pointerType === 'touch' ||
                e.button !== 0 ||
                drag ||
                e.target.closest(
                    'button, a, select, input, .network-card, .network-hit, .group-link',
                )
            )
                return;
            drag = { x: e.clientX, y: e.clientY, id: e.pointerId };
            viewport.setPointerCapture( e.pointerId );
            tip.hidden = true;
            viewport.classList.add( 'dragging' );
        };
        viewport.onpointermove = ( e ) => {
            if ( !drag || drag.id !== e.pointerId ) return;
            panBy( e.clientX - drag.x, e.clientY - drag.y );
            drag.x = e.clientX;
            drag.y = e.clientY;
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
            savedView = null;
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
    return {
        setFocus,
        clearFocus: () => setFocus( focus ),
        hoverPaper,
        toggleGroup,
        locatePaper,
        toggleOverview,
        zoomAt,
        refreshFilters() {
            hover = null;
            tip.hidden = true;
            updateEdges();
        },
        dispose() {
            observer.disconnect();
            canvasListeners.abort();
        },
    };
}
