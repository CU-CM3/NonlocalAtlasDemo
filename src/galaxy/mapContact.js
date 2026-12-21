// Use a diameter just wider than the roof. Chart labels have no roof radius.
export const tapRadius = ( pin ) => Math.max( 12, ( pin.r ?? 0 ) * 1.005 );

// A small globe, comparison or distance chart can put two points less than
// 24 px apart. Share space without moving the plots, labels or rings.
// During a rotation, a roof can nearly hide another. In that case keep
// both centers on the image and let the reader zoom or use the selector.
export function buttonCenters( pins, layout, arrows = [] ) {
    if ( pins.length < 2 ) return;
    // Keep each arrow on its arc. In a crowded pair, limit the disk to
    // half the gap plus 4 px. This leaves room to shift it off the other
    // roof without losing the original center. The halo stays full size.
    const locked = arrows.map( ( a ) => ( { ...a.marker, radius: 13 } ) );
    const points = [
        ...locked,
        ...pins.map( ( p ) => ( {
            x: p.x,
            y: p.y,
            radius: Math.min( tapRadius( p ), Math.max( 12, ( p.gap ?? Infinity ) / 2 + 4 ) ),
        } ) ),
    ];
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
                const needed = a.radius + b.radius;
                const gap = needed + 0.5 - Math.abs( delta );
                if ( gap < 0.1 ) continue;
                const share = fixed ? 1 : 0.5;
                if ( share * gap > 6 || a.round || b.round ) {
                    // For close diagonal neighbors use the round disks. Moving
                    // their bounding boxes apart would miss the original roofs.
                    if ( !pins[ i - locked.length ].r ) return;
                    a.round = true;
                    if ( !fixed ) b.round = true;
                    const d = Math.hypot( a.x - b.x, a.y - b.y );
                    if ( !d || d >= needed + 0.1 ) continue;
                    const step = ( share * ( needed + 0.25 - d ) ) / d;
                    for ( const key of [ 'x', 'y' ] ) {
                        const shift = step * ( a[ key ] - b[ key ] );
                        a[ key ] += shift;
                        if ( !fixed ) b[ key ] -= shift;
                    }
                } else {
                    const shift = share * gap * Math.sign( delta );
                    a[ axis ] += shift;
                    if ( !fixed ) b[ axis ] -= shift;
                }
                apart = false;
                moved = true;
            }
        }
        if ( apart ) break;
    }
    if ( !moved ) return;
    // Leave a fraction of a pixel inside the edge even for a tap 6 px
    // from the original center. Browser hit tests exclude the far edge.
    const centers = points.slice( locked.length );
    const maxShift = 5.9;
    for ( const [ i, q ] of centers.entries() ) {
        const p = pins[ i ];
        const d = Math.hypot( p.x - q.x, p.y - q.y );
        if ( d > maxShift ) {
            q.x = p.x + ( maxShift * ( q.x - p.x ) ) / d;
            q.y = p.y + ( maxShift * ( q.y - p.y ) ) / d;
        }
    }
    for ( const [ i, q ] of centers.entries() ) {
        if ( Math.min( q.x, q.y, layout.width - q.x, layout.height - q.y ) < q.radius ) return;
        for ( let j = 0; j < i + locked.length; j++ ) {
            const b = points[ j ];
            const needed = q.radius + b.radius;
            const dx = Math.abs( b.x - q.x );
            const dy = Math.abs( b.y - q.y );
            if ( Math.max( dx, dy ) >= needed ) continue;
            // Limiting the shift can bring two corners back together.
            // Globe targets can use disks here. Chart labels cannot.
            if ( !pins[ i ].r || Math.hypot( dx, dy ) < needed ) return;
            q.round = true;
            if ( j >= locked.length ) b.round = true;
        }
    }
    return centers;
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
