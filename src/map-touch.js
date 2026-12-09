// Keep ordinary taps on paper titles and links. Capture only after a drag or pinch starts.
export function bindMapTouch( viewport, { panBy, zoomAt, signal } ) {
    const touches = new Map();
    let moving = false;
    let origin;

    function measure() {
        const [ a, b = a ] = touches.values();
        return {
            x: ( a.clientX + b.clientX ) / 2,
            y: ( a.clientY + b.clientY ) / 2,
            distance: Math.hypot( a.clientX - b.clientX, a.clientY - b.clientY ),
        };
    }

    function start( event ) {
        if ( !touches.size ) moving = false;
        if ( event.pointerType !== 'touch' ) return;
        touches.set( event.pointerId, event );
        if ( touches.size < 2 ) return;
        moving = true;
        origin = viewport.getBoundingClientRect();
        for ( const id of touches.keys() ) viewport.setPointerCapture( id );
    }

    function move( event ) {
        const last = touches.get( event.pointerId );
        if ( !last ) return;
        if ( !moving ) {
            if ( Math.hypot( event.clientX - last.clientX, event.clientY - last.clientY ) < 6 ) return;
            moving = true;
            viewport.setPointerCapture( event.pointerId );
        }
        const before = measure();
        touches.set( event.pointerId, event );
        const after = measure();
        // Move the old midpoint under the new one before scaling around it.
        panBy( after.x - before.x, after.y - before.y );
        if ( before.distance && after.distance && before.distance !== after.distance ) {
            zoomAt( after.distance / before.distance, after.x - origin.left, after.y - origin.top );
        }
    }

    function end( event ) {
        touches.delete( event.pointerId );
    }

    // A short drag can still generate a click on the original button after pointerup.
    function guardClick( event ) {
        if ( !moving || !event.detail ) return;
        event.preventDefault();
        event.stopPropagation();
    }

    viewport.addEventListener( 'click', guardClick, { capture: true, signal } );
    viewport.addEventListener( 'pointerdown', start, { signal } );
    viewport.addEventListener( 'pointermove', move, { signal } );
    viewport.addEventListener( 'pointerup', end, { signal } );
    viewport.addEventListener( 'pointercancel', end, { signal } );
}
