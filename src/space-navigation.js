// Directions are relative to the camera. Moving right slides the map to the left.
const directions = new Map( [
    [ 'w', 'closer' ],
    [ 's', 'farther' ],
    [ 'a', 'left' ],
    [ 'd', 'right' ],
    [ 'q', 'down' ],
    [ 'e', 'up' ],
    [ 'arrowleft', 'left' ],
    [ 'arrowright', 'right' ],
    [ 'arrowup', 'up' ],
    [ 'arrowdown', 'down' ],
] );

export function cameraStep( held, seconds ) {
    const axis = ( positive, negative ) => Number( held.has( positive ) ) - Number( held.has( negative ) );
    const x = axis( 'right', 'left' );
    const y = axis( 'down', 'up' );
    const distance = ( 430 * seconds ) / Math.max( 1, Math.hypot( x, y ) );
    return {
        dx: -x * distance,
        dy: -y * distance,
        scale: Math.exp( axis( 'closer', 'farther' ) * seconds * 1.3 ),
        yaw: axis( 'turn-right', 'turn-left' ) * seconds * 1.6,
        pitch: axis( 'turn-up', 'turn-down' ) * seconds * 1.6,
    };
}

// A held key must not keep moving past the last paper on either axis.
// Allow travel back towards the map even if a drag took it offscreen.
export function panDistance( nodes, axis, size, step ) {
    if ( !step ) return 0;
    let room = 0;
    for ( const node of nodes ) {
        const distance = step > 0 ? size - node[ axis ] : node[ axis ];
        room = Math.max( room, distance - 32 );
    }
    return Math.sign( step ) * Math.min( Math.abs( step ), room );
}

// Normalize mouse notches, trackpad deltas and trackpad pinch gestures.
export function wheelDistance( event, height ) {
    const unit = event.deltaMode === 1 ? 16 : event.deltaMode === 2 ? height : 1;
    const delta = -event.deltaY * unit * ( event.ctrlKey ? 0.009 : 0.0018 );
    return Math.max( -0.28, Math.min( 0.28, delta ) );
}

export function bindSpaceNavigation(
    scene,
    { panBy, orbit, magnify, zoomAt, framePaper, resetView, signal },
) {
    const shell = scene.closest( '.network-shell' );
    const reducedMotion = matchMedia( '(prefers-reduced-motion: reduce)' );
    const keys = new Map();
    let frame;
    let last;
    let wheel;
    function stop() {
        keys.clear();
        wheel = null;
        cancelAnimationFrame( frame );
        frame = null;
    }
    function available( target ) {
        return (
            !document.hidden &&
            !shell.closest( '[hidden]' ) &&
            !document.querySelector( 'dialog[open]' ) &&
            ( target === document.body ||
                shell.contains( target ) ||
                target.closest( '.masthead.on-canvas' ) ) &&
            !target.isContentEditable &&
            !target.closest( 'input, textarea, select, [role="textbox"]' )
        );
    }
    function move( held, seconds ) {
        const { dx, dy, scale, yaw, pitch } = cameraStep( held, seconds );
        if ( yaw || pitch ) orbit( yaw, pitch );
        if ( dx || dy ) panBy( dx, dy );
        if ( scale !== 1 ) magnify( scale );
    }
    function animate( now ) {
        frame = null;
        if ( !available( keys.size ? document.activeElement : scene ) ) return stop();
        const seconds = Math.max( 0, Math.min( 0.064, ( now - last ) / 1000 ) );
        last = now;
        if ( keys.size ) move( new Set( keys.values() ), seconds );
        if ( wheel ) {
            const { distance, x, y } = wheel;
            const remaining = distance * Math.exp( -seconds / 0.042 );
            if ( Math.abs( remaining ) < 0.002 ) wheel = null;
            else wheel.distance = remaining;
            zoomAt( Math.exp( distance - ( wheel ? remaining : 0 ) ), x, y );
        }
        if ( keys.size || wheel ) frame = requestAnimationFrame( animate );
    }
    function start() {
        if ( frame != null ) return;
        last = performance.now();
        frame = requestAnimationFrame( animate );
    }
    function keydown( event ) {
        if (
            event.defaultPrevented ||
            event.isComposing ||
            event.ctrlKey ||
            event.altKey ||
            event.metaKey
        )
            return;
        const key = event.key.toLowerCase();
        if ( !directions.has( key ) && ![ 'f', 'home', '+', '=', '-' ].includes( key ) ) return;
        if ( !available( event.target ) ) return;
        event.preventDefault();
        wheel = null;
        if ( key === 'home' || key === 'f' ) {
            stop();
            if ( !event.repeat ) key === 'home' ? resetView() : framePaper();
            return;
        }
        if ( !directions.has( key ) ) {
            magnify( key === '-' ? 1 / 1.25 : 1.25 );
            return;
        }
        // Apply one short step even if keyup arrives before the first display frame.
        // Held movement runs on the display clock, independent of OS key repeat.
        if ( event.repeat || keys.has( key ) ) return;
        const turn = event.shiftKey && key.startsWith( 'arrow' );
        const action = ( turn ? 'turn-' : '' ) + directions.get( key );
        keys.set( key, action );
        move( new Set( [ action ] ), 0.065 );
        start();
    }
    function keyup( event ) {
        if ( keys.delete( event.key.toLowerCase() ) && !keys.size && !wheel ) stop();
    }
    function onWheel( event ) {
        if ( !event.deltaY ) return;
        event.preventDefault();
        const bounds = scene.getBoundingClientRect();
        const x = event.clientX - bounds.left;
        const y = event.clientY - bounds.top;
        const distance = wheelDistance( event, bounds.height );
        if ( reducedMotion.matches ) return zoomAt( Math.exp( distance ), x, y );
        // A direction change immediately discards the previous wheel's momentum.
        const carry = wheel && wheel.distance * distance > 0 ? wheel.distance : 0;
        wheel = { x, y, distance: Math.max( -0.65, Math.min( 0.65, carry + distance ) ) };
        start();
    }
    document.addEventListener( 'keydown', keydown, { signal } );
    document.addEventListener( 'keyup', keyup, { signal } );
    document.addEventListener(
        'focusin',
        ( event ) => {
            if ( keys.size && !available( event.target ) ) stop();
        },
        { signal },
    );
    document.addEventListener( 'visibilitychange', stop, { signal } );
    window.addEventListener( 'blur', stop, { signal } );
    document.addEventListener(
        'pointerdown',
        ( event ) => {
            // A drag can steer the camera while movement keys are held.
            if ( scene.contains( event.target ) ) wheel = null;
            else stop();
        },
        { capture: true, signal },
    );
    scene.addEventListener( 'wheel', onWheel, { passive: false, signal } );
    signal.addEventListener( 'abort', stop, { once: true } );
}
