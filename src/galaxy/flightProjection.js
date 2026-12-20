export const dot = ( a, b ) => a[ 0 ] * b[ 0 ] + a[ 1 ] * b[ 1 ] + a[ 2 ] * b[ 2 ];
export const cross = ( [ x, y, z ], [ a, b, c ] ) => [ y * c - z * b, z * a - x * c, x * b - y * a ];
export const diff = ( a, b ) => [ a[ 0 ] - b[ 0 ], a[ 1 ] - b[ 1 ], a[ 2 ] - b[ 2 ] ];
export const unit = ( v ) => {
    const size = Math.sqrt( dot( v, v ) );
    return v.map( ( n ) => n / size );
};
export const mix = ( a, b, u, v ) => a.map( ( n, i ) => u * n + v * b[ i ] );

// A pinhole camera in world space. The cockpit uses the same orthonormal
// basis, focal length and off-axis projection as the WebGL renderer.
export function flightPoint( layout, pose, body ) {
    const v = diff( body.position, pose.eye );
    const depth = -dot( v, pose.back );
    if ( depth <= body.radius ) return;
    const scale = pose.focal / depth;
    const x = layout.width * ( 0.5 + pose.x ) + scale * dot( v, pose.right );
    const y = layout.height * ( 0.5 + pose.y ) - scale * dot( v, pose.up );
    const r = scale * body.radius;
    return { ...body, x, y, r, z: -depth, layer: -dot( v, v ) };
}
