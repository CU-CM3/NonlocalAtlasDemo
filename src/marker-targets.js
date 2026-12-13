// SVG coordinates are CSS pixels. Keep the full hit circle wherever it is unshared.
export const hitRadius = 12;
const square = [
    [ -hitRadius, -hitRadius ],
    [ hitRadius, -hitRadius ],
    [ hitRadius, hitRadius ],
    [ -hitRadius, hitRadius ],
];

// Cut a convex polygon along the perpendicular bisector between (0, 0) and (dx, dy).
// The remaining points are closer to this marker than to the other one.
function clipToNearest( polygon, dx, dy, distanceSquared ) {
    const side = ( [ x, y ] ) => x * dx + y * dy - distanceSquared / 2;
    const result = [];
    let start = polygon.at( -1 );
    let a = side( start );
    for ( const end of polygon ) {
        const b = side( end );
        if ( ( a < 0 && b > 0 ) || ( a > 0 && b < 0 ) ) {
            const t = a / ( a - b );
            result.push( [ start[ 0 ] + t * ( end[ 0 ] - start[ 0 ] ), start[ 1 ] + t * ( end[ 1 ] - start[ 1 ] ) ] );
        }
        if ( b <= 0 ) result.push( end );
        start = end;
        a = b;
    }
    return result;
}

export function markerTarget( point, nodes ) {
    let polygon = square;
    const nearby = [];
    for ( const other of nodes ) {
        if ( other === point ) continue;
        const dx = other.x - point.x;
        const dy = other.y - point.y;
        const distanceSquared = dx * dx + dy * dy;
        if ( distanceSquared >= ( 2 * hitRadius ) ** 2 ) continue;
        nearby.push( { paper: other.paper, distanceSquared } );
        // Papers projected to the exact same spot remain accessible in the picker.
        if ( distanceSquared ) polygon = clipToNearest( polygon, dx, dy, distanceSquared );
    }
    nearby.sort( ( a, b ) => a.distanceSquared - b.distanceSquared );
    return {
        points: polygon === square ? null : polygon.join( ' ' ),
        nearby: nearby.map( ( entry ) => entry.paper ),
    };
}
