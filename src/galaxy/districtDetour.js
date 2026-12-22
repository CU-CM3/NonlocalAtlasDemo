// When a single arc would cross another building, find a path between
// the footprints. The sparse visibility graph also contains the corners
// of the two labels. Solve in screen coordinates so the arrow stays legible.
function clear( p, q, circles, labels ) {
    const dx = q.x - p.x,
        dy = q.y - p.y;
    const length2 = dx * dx + dy * dy;
    for ( const box of labels ) {
        const x = p.x - box.x,
            y = p.y - box.y;
        if ( Math.abs( x + 0.5 * dx ) > box.a + Math.abs( dx ) * 0.5 ) continue;
        if ( Math.abs( y + 0.5 * dy ) > box.b + Math.abs( dy ) * 0.5 ) continue;
        if ( Math.abs( x * dy - y * dx ) <= box.a * Math.abs( dy ) + box.b * Math.abs( dx ) ) return false;
    }
    for ( const c of circles ) {
        if ( p === c || q === c ) continue;
        const x = p.x - c.x,
            y = p.y - c.y;
        const t = length2 ? Math.max( 0, Math.min( 1, -( dx * x + dy * y ) / length2 ) ) : 0;
        if ( ( x + t * dx ) ** 2 + ( y + t * dy ) ** 2 < c.r ** 2 ) return false;
    }
    return true;
}

function polyline( { a, b, width, height, labels, others }, margin ) {
    const boxes = labels.map( ( p ) => ( { ...p, a: p.w / 2 + margin, b: p.h / 2 + margin } ) );
    const circles = [ a, b, ...others ].map( ( p ) => ( { ...p, r: p.hit + margin } ) );
    const [ from, to ] = circles;
    const via = [ from, to ];
    function add( x, y ) {
        if ( x < margin || x > width - margin || y < margin || y > height - margin ) return;
        const p = { x, y };
        if ( clear( p, p, circles, boxes ) ) via.push( p );
    }
    for ( const c of circles ) {
        const radius = ( c.r + 0.6 ) / Math.cos( Math.PI / 12 );
        for ( let i = 0; i < 12; i++ )
            add(
                c.x + radius * Math.cos( ( i * Math.PI ) / 6 ),
                c.y + radius * Math.sin( ( i * Math.PI ) / 6 ),
            );
    }
    for ( const box of boxes ) {
        for ( const i of [ -1, 1 ] )
            for ( const j of [ -1, 1 ] ) add( box.x + i * ( box.a + 1 ), box.y + j * ( box.b + 1 ) );
    }
    for ( const node of via ) {
        node.cost = Infinity;
        node.remaining = Math.hypot( to.x - node.x, to.y - node.y );
    }
    from.cost = 0;
    let next = from;
    while ( next ) {
        const p = next;
        if ( p === to ) {
            const route = [];
            for ( let node = to; node; node = node.previous ) route.push( node );
            return route.reverse();
        }
        p.done = true;
        let best = Infinity;
        next = null;
        for ( const q of via ) {
            if ( q.done ) continue;
            // Keep a route around a dense row moving toward its destination.
            const forward = ( q.x - p.x ) * ( b.x - a.x ) + ( q.y - p.y ) * ( b.y - a.y );
            const cost = p.cost + Math.sqrt( ( p.x - q.x ) ** 2 + ( p.y - q.y ) ** 2 );
            if ( forward >= 0 && cost < q.cost && clear( p, q, circles, boxes ) ) {
                q.cost = cost;
                q.previous = p;
            }
            if ( q.cost + q.remaining < best ) {
                best = q.cost + q.remaining;
                next = q;
            }
        }
    }
}

export function detour( field, margin ) {
    const route = polyline( field, margin );
    if ( !route ) return;
    const samples = [];
    for ( let i = 1; i < route.length; i++ ) {
        const p = route[ i - 1 ],
            q = route[ i ];
        const n = Math.max( 2, Math.min( 200, Math.ceil( ( q.cost - p.cost ) / 4 ) ) );
        for ( let j = 1; j <= n; j++ ) {
            samples.push( { x: p.x + ( ( q.x - p.x ) * j ) / n, y: p.y + ( ( q.y - p.y ) * j ) / n } );
        }
    }
    return samples;
}
