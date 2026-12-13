// Keep ordinary taps on paper titles and links. Capture only after a drag or pinch starts.
export function bindMapTouch( viewport, { panBy, dragBy = panBy, zoomAt, onHold, signal } ) {
    const touches = new Map();
    let moving = false;
    let origin;
    let holdTimer;
    let releaseHold;

    function cancelHold() {
        clearTimeout( holdTimer );
        if ( !releaseHold ) return;
        releaseHold();
        releaseHold = null;
        // Releasing a preview must not also tap the paper.
        moving = true;
    }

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
        if ( touches.size === 1 ) {
            if ( onHold )
                holdTimer = setTimeout( () => {
                    releaseHold = onHold( event.target );
                }, 380 );
            return;
        }
        cancelHold();
        moving = true;
        origin = viewport.getBoundingClientRect();
        for ( const id of touches.keys() ) viewport.setPointerCapture( id );
    }

    function move( event ) {
        const last = touches.get( event.pointerId );
        if ( !last ) return;
        if ( !moving ) {
            if ( Math.hypot( event.clientX - last.clientX, event.clientY - last.clientY ) < 6 ) return;
            cancelHold();
            moving = true;
            viewport.setPointerCapture( event.pointerId );
        }
        const before = measure();
        touches.set( event.pointerId, event );
        const after = measure();
        // Move the old midpoint under the new one before scaling around it.
        const moveBy = touches.size === 1 ? dragBy : panBy;
        moveBy( after.x - before.x, after.y - before.y );
        if ( before.distance && after.distance && before.distance !== after.distance ) {
            zoomAt( after.distance / before.distance, after.x - origin.left, after.y - origin.top );
        }
    }

    function end( event ) {
        if ( touches.delete( event.pointerId ) ) cancelHold();
    }

    // A touch can synthesize mousedown (which focuses the marker) and click after release.
    function guardActivation( event ) {
        if ( !moving || ( event.type === 'click' && !event.detail ) ) return;
        event.preventDefault();
        event.stopPropagation();
    }

    viewport.addEventListener( 'click', guardActivation, { capture: true, signal } );
    if ( onHold ) {
        viewport.addEventListener( 'mousedown', guardActivation, { capture: true, signal } );
        signal?.addEventListener( 'abort', cancelHold, { once: true } );
    }
    viewport.addEventListener( 'pointerdown', start, { signal } );
    viewport.addEventListener( 'pointermove', move, { signal } );
    viewport.addEventListener( 'pointerup', end, { signal } );
    viewport.addEventListener( 'pointercancel', end, { signal } );
    viewport.addEventListener(
        'lostpointercapture',
        ( event ) => {
            // Taking capture from a paper also reports that paper's loss on the viewport.
            if ( event.target === viewport ) end( event );
        },
        { signal },
    );
}
