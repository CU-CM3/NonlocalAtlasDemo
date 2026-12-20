// A narrow comparison or a distance chart can put two points less than
// 24 px apart. Share space without moving the plots, labels or rings.
// During a rotation, a roof can nearly hide another. In that case keep
// both centers on the image and let the reader zoom or use the selector.
export function buttonCenters( pins, layout, arrows = [] ) {
    if ( pins.length < 2 || pins.some( ( p ) => p.r >= 12 ) ) return;
    // The arrows stay on their arcs. Share a gap only when both of
    // its ends are movable. Each pin needs a 12 px radius, an arrow 13.
    const locked = arrows.map( ( a ) => a.marker );
    const points = [ ...locked, ...pins.map( ( p ) => ( { x: p.x, y: p.y } ) ) ];
    let moved = false;
    for ( let pass = 0; pass < 10; pass++ ) {
        let apart = true;
        for ( const [ i, a ] of points.entries() ) {
            if ( i < locked.length ) continue;
            for ( let j = 0; j < i; j++ ) {
                const b = points[ j ];
                const axis = Math.abs( a.x - b.x ) > Math.abs( a.y - b.y ) ? 'x' : 'y';
                const delta = a[ axis ] - b[ axis ];
                const fixed = j < locked.length;
                const gap = ( fixed ? 25.5 : 24.5 ) - Math.abs( delta );
                if ( gap < 0.1 ) continue;
                const shift = ( fixed ? 1 : 0.5 ) * gap * Math.sign( delta );
                a[ axis ] += shift;
                if ( !fixed ) b[ axis ] -= shift;
                apart = false;
                moved = true;
            }
        }
        if ( apart ) break;
    }
    if ( !moved ) return;
    // A tap within 6 px of an original roof center must still select it.
    for ( const [ i, p ] of pins.entries() ) {
        const q = points[ i + locked.length ];
        if ( Math.hypot( p.x - q.x, p.y - q.y ) > 6 ) return;
        if ( Math.min( q.x, q.y, layout.width - q.x, layout.height - q.y ) < 12 ) return;
        for ( const [ j, b ] of points.entries() ) {
            const needed = j < locked.length ? 25 : 24;
            if ( b !== q && Math.max( Math.abs( b.x - q.x ), Math.abs( b.y - q.y ) ) < needed ) return;
        }
    }
    return points.slice( locked.length );
}

// A touch browser can shift a tap to a nearby large button before it
// dispatches pointerdown. Its pointer coordinates still identify the disk
// under the finger. Retain that disk for both a tap and a long press.
export function mapContact( stage, signal ) {
    let point;
    function start( event ) {
        point = null;
        if ( event.pointerType !== 'touch' || !event.isPrimary ) return;
        const hit = document.elementFromPoint( event.clientX, event.clientY );
        let button = hit?.closest(
            'button[data-map-key], button[data-map-body], button[data-map-label], button.passage-jump',
        );
        // The stroke and its arrow have one destination. A browser can
        // shift a tap on the stroke to a nearby building.
        const line = hit?.closest( 'path[data-map-key]' );
        if ( !button && line?.dataset.mapKey.startsWith( 'm-' ) )
            button = [ ...stage.querySelectorAll( 'button[data-orbit-mention]' ) ].find(
                ( item ) => item.dataset.mapKey === line.dataset.mapKey,
            );
        if ( !button || !stage.contains( button ) || button.contains( event.target ) ) return;
        point = { button, start: event.timeStamp };
    }
    function correct( event ) {
        const pending = point;
        point = null;
        if ( !pending || event.defaultPrevented || !event.detail ) return;
        const { button, start } = pending;
        if (
            event.timeStamp - start > 900 ||
            !stage.contains( button ) ||
            button.contains( event.target )
        )
            return;
        event.stopPropagation();
        event.preventDefault();
        button.click();
    }
    stage.addEventListener( 'pointerdown', start, { signal, capture: true } );
    stage.addEventListener(
        'pointercancel',
        () => {
            point = null;
        },
        { signal },
    );
    // Register after the drag and pinch guards. Never turn a gesture into a tap.
    stage.addEventListener( 'click', correct, { signal, capture: true } );
    return ( target ) => point?.button || target;
}
