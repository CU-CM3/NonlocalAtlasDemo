import { bindMapTouch } from '../map-touch.js';
import { wheelDistance } from '../space-navigation.js';
import { clamp, homeCamera, project, projectedSites } from './layout.js';
import { flightPath, labelOpacity } from './flight.js';

export function boundedCamera( pose ) {
    const zoom = clamp( pose.zoom, 0.6, 5 );
    const bound = 0.37 * zoom + 0.22;
    return {
        zoom,
        yaw: pose.yaw,
        pitch: clamp( pose.pitch, -1.46, 1.46 ),
        x: clamp( pose.x, -bound, bound ),
        y: clamp( pose.y, -bound, bound ),
    };
}

// History contains coordinates, never a live controller or a WebGL object.
export function savedCamera( source ) {
    if ( !source ) return;
    const { x, y, pitch, yaw, zoom } = source;
    if ( [ x, y, pitch, yaw, zoom ].every( Number.isFinite ) )
        return boundedCamera( { x, y, pitch, yaw, zoom } );
}

// A close-up can have a manual view of its own. Keep the original globe
// view separate so closing a result still returns to the previous altitude.
export function cameraBookmark( key, last, globe, claimId ) {
    const pose = claimId || !last ? globe : last;
    const focused = claimId && last && !last.follows;
    if ( ( !pose || pose === homeCamera ) && !focused ) return;
    const record = { key };
    if ( pose ) record.pose = { ...pose };
    if ( focused ) {
        record.claimId = claimId;
        record.closeup = { ...last };
    }
    return record;
}

export function magnified( pose, amount, x = 0.5, y = 0.5 ) {
    const zoom = clamp( pose.zoom * amount, 0.6, 5 );
    const factor = zoom / pose.zoom;
    return boundedCamera( {
        ...pose,
        zoom,
        x: pose.x * factor + ( x - 0.5 ) * ( 1 - factor ),
        y: pose.y * factor + ( y - 0.5 ) * ( 1 - factor ),
    } );
}

// Zoom and pan the entire map. Keep the current angle unless the two
// disks overlap, another body obscures one of them, or a label cannot fit.
export function framePair( layout, pose, ids ) {
    const { bodies, width, height } = layout;
    const ends = bodies.filter( ( body ) => ids.includes( body.planet?.id ) );
    if ( ends.length !== 2 || !width || !height ) return;
    let best,
        lowest = Infinity;
    function consider( yaw, pitch ) {
        const view = { ...homeCamera, yaw, pitch };
        const points = ends.map( ( body ) => {
            const p = project( body.position, layout, view );
            return { ...p, r: body.radius * p.scale };
        } );
        const [ a, b ] = points;
        const zoom = Math.min(
            5,
            ( width * 0.68 ) / ( Math.abs( a.x - b.x ) + a.r + b.r ),
            ( height * 0.64 ) / ( Math.abs( a.y - b.y ) + a.r + b.r ),
        );
        const camera = boundedCamera( {
            yaw,
            pitch,
            zoom,
            x: ( 0.5 - ( a.x + b.x ) / ( 2 * width ) ) * zoom,
            y: ( 0.5 - ( a.y + b.y ) / ( 2 * height ) ) * zoom,
        } );
        const space = ( Math.hypot( a.x - b.x, a.y - b.y ) - a.r - b.r ) * camera.zoom;
        let cost = 6 * ( Math.abs( yaw - pose.yaw ) + Math.abs( pitch - pose.pitch ) );
        cost += Math.max( 0, 62 - space );
        for ( const body of ends ) {
            const p = project( body.position, layout, camera );
            const r = p.scale * body.radius;
            const edge = Math.min( p.x, width - p.x, p.y, height - p.y );
            cost += 10 * Math.max( 0, r + 24 - edge );
            for ( const neighbor of bodies ) {
                if ( ends.includes( neighbor ) ) continue;
                const q = project( neighbor.position, layout, camera );
                const gap = Math.hypot( q.x - p.x, q.y - p.y ) - q.scale * neighbor.radius - r;
                cost += Math.max( 0, 5 - gap ) * ( q.z > p.z ? 3 : 1 );
            }
        }
        if ( cost < lowest ) {
            lowest = cost;
            best = camera;
        }
    }
    consider( pose.yaw, pose.pitch );
    if ( lowest ) {
        for ( const dy of [ 0, 0.36, -0.36, 0.78, -0.78 ] )
            for ( const dx of [ 0, 0.42, -0.42, 0.9, -0.9 ] )
                consider( pose.yaw + dx, clamp( pose.pitch + dy, -1.46, 1.46 ) );
        consider( pose.yaw - ( pose.yaw % ( 2 * Math.PI ) ), 0 );
    }
    return best;
}

// A comparison keeps the full planet visible. The selected result faces
// the reader even when the two worlds start on opposite meridians.
export function showSide( site ) {
    if ( !site ) return homeCamera;
    const [ x, y, z ] = site.normal;
    return { ...homeCamera, yaw: -Math.atan2( x, z ), pitch: Math.asin( y ) - 0.23 };
}

export function farSide( { yaw, pitch } ) {
    return { ...homeCamera, yaw: yaw + Math.PI, pitch: -pitch };
}

export function faceSite( site, layout ) {
    if ( !site ) return homeCamera;
    const [ x, y, z ] = site.normal;
    // Face the local meridian. Stay on this side of the pole so the next
    // drag starts at the same elevation, even at high southern latitudes.
    const latitude = Math.asin( y );
    const pose = { ...homeCamera, yaw: -Math.atan2( x, z ), zoom: 2.4 };
    // In a group of related results a tall neighbor can stand directly
    // on the horizon above the current roof. Move up until both are clear.
    for ( const tilt of [ 0.93, 0.8, 0.67, 0.54, 0.41 ] ) {
        pose.pitch = Math.max( -1.46, latitude - tilt );
        const pins = projectedSites( layout, pose );
        const p = pins.find( ( pin ) => pin.site === site.site );
        if (
            p.visible &&
            pins.every(
                ( q ) =>
                    q === p || !q.visible || Math.hypot( p.x - q.x, p.y - q.y ) > 1.24 * ( p.r + q.r ),
            )
        )
            break;
    }
    const anchor = project( site.position, layout, pose );
    return { ...pose, y: 0.55 - anchor.y / layout.height, follows: site.site.code };
}

// Ask for frames only during a flight. Park immediately on hide or reduced motion.
export function flightControl( setPose, signal ) {
    const reduced = window.matchMedia( '(prefers-reduced-motion: reduce)' );
    const skipMotion = () => reduced.matches || document.hidden;
    let frame, goal;
    function cancel() {
        cancelAnimationFrame( frame );
        frame = goal = null;
    }
    function finish() {
        if ( goal ) setPose( goal );
        cancel();
    }
    // An event for a visible tab or restored motion can arrive after the next flight starts.
    function checkMotion() {
        if ( skipMotion() ) finish();
    }
    function animate( target, duration, apply, pace = false ) {
        cancel();
        if ( skipMotion() ) return setPose( target );
        goal = target;
        let then, last;
        let adjustment = 0;
        function step( now ) {
            if ( !goal ) return;
            const delay = Math.max( 0, now - last );
            last = now;
            // A driver can compile the destination materials on first use.
            // Leave time for arrival even when that frame takes a long time.
            if ( pace && delay > 130 && now - then < 1600 ) {
                const gap = Math.min( 520 - adjustment, delay - 82 );
                adjustment += gap;
                then += gap;
            }
            const p = clamp( ( now - then ) / duration, 0, 1 );
            if ( p === 1 ) return finish();
            apply( p, delay );
            frame = requestAnimationFrame( step );
        }
        // The first draw of a surface can compile a shader. Start the clock
        // after that draw so a slow first frame does not skip the flight.
        apply( 0 );
        frame = requestAnimationFrame( ( now ) => {
            then = Math.max( performance.now(), now );
            last = then;
            frame = requestAnimationFrame( step );
        } );
    }
    function fly( start, target, duration = 590, follow ) {
        const sample = flightPath( start, target, follow );
        animate( target, duration, ( p ) => {
            const pose = sample( p * p * ( 3 - 2 * p ) );
            setPose( pose, follow ? labelOpacity( pose.zoom, target.zoom ) : 1 );
        } );
    }
    function cross( target, sample ) {
        let slow = 0;
        animate(
            target,
            820,
            ( t, delay ) => {
                const pass = sample( t );
                // Keep text and idle views at device resolution. Limit the
                // moving buffer only after consecutive slow frames.
                if ( delay >= 42 ) slow++;
                else if ( slow < 2 ) slow = 0;
                if ( slow >= 2 ) pass.compact = true;
                setPose( pass.amount < 0.5 ? pass.orbit : pass.street, 0, pass );
            },
            true,
        );
    }
    reduced.addEventListener( 'change', checkMotion, { signal } );
    document.addEventListener( 'visibilitychange', checkMotion, { signal } );
    signal.addEventListener( 'abort', cancel, { once: true } );
    return { cancel, finish, fly, cross, target: () => goal };
}

export function cameraControls( element, { getPose, move, turn = move, reset, onHold, signal } ) {
    const zoomAt = ( amount, x, y ) =>
        move( magnified( getPose(), amount, x / element.clientWidth, y / element.clientHeight ) );
    const orbit = ( dx, dy ) => {
        const p = getPose();
        const unit = 3.6 / Math.max( 200, Math.min( element.clientWidth, element.clientHeight ) );
        turn( boundedCamera( { ...p, yaw: p.yaw + dx * unit, pitch: p.pitch + dy * unit } ), p );
    };
    const panBy = ( dx, dy ) => {
        const p = getPose();
        move(
            boundedCamera( {
                ...p,
                x: p.x + dx / element.clientWidth,
                y: p.y + dy / element.clientHeight,
            } ),
        );
    };
    bindMapTouch( element, { dragBy: orbit, panBy, zoomAt, onHold, signal } );
    let last, dragged;
    function start( event ) {
        if ( event.pointerType === 'touch' || event.button !== 0 ) return;
        last = event;
        dragged = false;
    }
    function drag( event ) {
        if ( last?.pointerId !== event.pointerId ) return;
        if ( !event.buttons ) return stop();
        const dx = event.clientX - last.clientX,
            dy = event.clientY - last.clientY;
        if ( !dragged && Math.hypot( dx, dy ) < 5 ) return;
        if ( !dragged ) element.setPointerCapture( event.pointerId );
        dragged = true;
        last = event;
        if ( event.shiftKey ) panBy( dx, dy );
        else orbit( dx, dy );
    }
    function stop() {
        last = null;
    }
    function guard( event ) {
        if ( dragged && event.detail && event.pointerType !== 'touch' ) {
            event.preventDefault();
            event.stopPropagation();
        }
        dragged = false;
    }
    function wheel( event ) {
        if ( !event.deltaY ) return;
        event.preventDefault();
        const box = element.getBoundingClientRect();
        zoomAt(
            Math.exp( wheelDistance( event, box.height ) ),
            event.clientX - box.left,
            event.clientY - box.top,
        );
    }
    function keydown( event ) {
        if ( event.metaKey || event.ctrlKey || event.altKey || event.defaultPrevented ) return;
        const key = event.key;
        if ( [ 'Home', '0' ].includes( key ) ) reset();
        else if ( [ '+', '=', '-' ].includes( key ) )
            move( magnified( getPose(), key === '-' ? 0.8 : 1.25 ) );
        else if ( key.startsWith( 'Arrow' ) ) {
            const dx = Number( key === 'ArrowRight' ) - Number( key === 'ArrowLeft' );
            const dy = Number( key === 'ArrowDown' ) - Number( key === 'ArrowUp' );
            if ( event.shiftKey ) orbit( dx * 23, dy * 23 );
            else panBy( -dx * 36, -dy * 36 );
        } else return;
        event.preventDefault();
    }
    element.addEventListener( 'wheel', wheel, { passive: false, signal } );
    element.addEventListener( 'keydown', keydown, { signal } );
    element.addEventListener( 'pointerdown', start, { signal } );
    element.addEventListener( 'pointermove', drag, { signal } );
    element.addEventListener( 'click', guard, { capture: true, signal } );
    for ( const event of [ 'pointercancel', 'lostpointercapture', 'pointerup' ] )
        element.addEventListener( event, stop, { signal } );
    window.addEventListener( 'blur', stop, { signal } );
}
