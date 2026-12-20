import { buildingHitHeight, clamp, homeCamera, project, projectedSites, rotate } from './layout.js';
import { fits } from './annotations.js';

function direction( a, b ) {
    const sum = a.map( ( n, i ) => n + b[ i ] );
    const [ x, y, z ] = sum;
    return {
        yaw: -Math.atan2( x, z ),
        pitch: Math.max( -1.46, Math.atan2( y, Math.hypot( x, z ) ) - 0.3 ),
    };
}

// Look between the two original plots. Reserve space for both buildings,
// their labels and the curve, including on a short landscape display.
export function faceMention( layout ) {
    const { width, height, sites } = layout;
    const angles = direction( sites[ 0 ].normal, sites[ 1 ].normal );
    const pose = { ...homeCamera, ...angles };
    const [ first, last ] = projectedSites( layout, pose );
    const radius = Math.max( first.r, last.r );
    const arc = projectedArc( layout, pose );
    const span = ( axis ) =>
        Math.max(
            Math.abs( first[ axis ] - last[ axis ] ) + radius * 3.6,
            ...arc.map( ( p ) => Math.abs( 2 * p[ axis ] - first[ axis ] - last[ axis ] ) ),
        );
    const zoom = clamp(
        Math.min(
            ( width - 44 ) / span( 'x' ),
            ( height - 70 ) / span( 'y' ),
            ( Math.min( width, height ) * 0.137 ) / radius,
        ),
        0.8,
        5,
    );
    return {
        ...angles,
        zoom,
        follows: 'mention',
        x: zoom * ( 0.5 - ( first.x + last.x ) / ( 2 * width ) ),
        y: zoom * ( 0.5 - ( first.y + last.y ) / ( 2 * height ) ) - 8 / height,
    };
}

const unit = ( vector ) => {
    const length = Math.hypot( ...vector );
    return vector.map( ( n ) => n / length );
};

// A vertical arc can cross the upper building's label. Test down, left,
// right and up against both buildings, the curve and its arrow.
function labels( layout, pins, points, marker ) {
    const radius = ( p ) => Math.max( p.r * 1.005, 12 );
    const occupied = [
        ...pins.map( ( p ) => ( { x: p.x, y: p.y, r: radius( p ) + 2 } ) ),
        ...points.map( ( p ) => ( { x: p.x, y: p.y, r: p === marker ? 12 : 4 } ) ),
    ];
    const tags = {};
    for ( const pin of pins ) {
        const x = radius( pin ) + 32,
            y = radius( pin ) + 18;
        for ( const [ dx, dy ] of [
            [ 0, y ],
            [ -x, 0 ],
            [ x, 0 ],
            [ 0, -y ],
        ] ) {
            const box = { x: pin.x + dx, y: pin.y + dy, w: 56, h: 28 };
            if ( !fits( box, layout, occupied ) ) continue;
            occupied.push( box );
            tags[ pin.key ] = { dx, dy };
            break;
        }
    }
    return tags;
}

// A lifted arc above the globe. The normal to the two radii gives the
// sideways bend. Keep its orientation in world space while the camera turns.
export function projectedArc( layout, pose, a = layout.sites[ 0 ], b = layout.sites[ 1 ], bend ) {
    const first = a.normal,
        last = b.normal;
    const [ x, y, z ] = first;
    const [ u, v, w ] = last;
    const side = unit( [ y * w - z * v, z * u - x * w, x * v - y * u ] );
    if ( bend == null ) {
        const [ across, up ] = rotate( side, direction( first, last ) );
        bend = Math.sign( Math.abs( up ) < 0.1 ? across : up ) * 0.24;
    }
    const gap = Math.hypot( x - u, y - v, z - w );
    const radius = Math.hypot( ...a.position );
    const points = [];
    for ( let i = 0; i <= 32; i++ ) {
        const t = i / 32;
        const lift = Math.sin( Math.PI * t ) * gap;
        const n = unit( first.map( ( q, k ) => q * ( 1 - t ) + last[ k ] * t + side[ k ] * bend * lift ) );
        const height =
            radius * ( 1 + 0.15 * lift ) + ( a.size * ( 1 - t ) + b.size * t ) * buildingHitHeight;
        const p = project(
            n.map( ( c ) => c * height ),
            layout,
            pose,
        );
        points.push( p );
    }
    return points;
}

export function mentionArc( layout, pose, pins ) {
    if ( pins.length !== 2 ) return;
    const points = projectedArc( layout, pose ).filter( ( p ) =>
        pins.every( ( s ) => Math.hypot( p.x - s.x, p.y - s.y ) >= Math.max( s.r, 12 ) + 5 ),
    );
    if ( points.length < 3 ) return;
    const mid = Math.floor( points.length / 2 );
    const before = points[ mid - 1 ],
        after = points[ mid + 1 ];
    const angle = Math.atan2( after.y - before.y, after.x - before.x );
    const marker = points[ mid ];
    return {
        start: points[ 0 ],
        room: Math.min(
            ...pins.map( ( p ) => Math.hypot( marker.x - p.x, marker.y - p.y ) - Math.max( 12, p.r ) ),
        ),
        marker,
        tags: labels( layout, pins, points, marker ),
        path: 'M' + points.map( ( p ) => p.x.toFixed( 1 ) + ',' + p.y.toFixed( 1 ) ).join( 'L' ),
        arrow: `translate(${marker.x} ${marker.y}) rotate(${( angle * 180 ) / Math.PI})`,
    };
}
