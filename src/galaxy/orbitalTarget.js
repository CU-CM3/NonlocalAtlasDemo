// The top of a building can remain visible over the limb of a planet.
// Bound each part by a short coaxial cylinder. The radius and end heights
// are in foundation units in the same local frame as buildings.js.
const base = [ 1.01, -0.1, 0.24 ];
const shells = {
    tower: [ base, [ 0.89, 0.2, 0.96 ], [ 0.62, 0.85, 1.96 ], [ 0.47, 1.95, 2.08 ], [ 0.29, 2.04, 2.48 ] ],
    hall: [ base, [ 0.95, 0.2, 0.64 ], [ 0.86, 0.59, 1.33 ] ],
    dish: [ base, [ 1.17, 0.22, 0.55 ], [ 0.76, 0.5, 1.59 ], [ 0.49, 1.4, 1.7 ] ],
};

// Intersect the sight line with the height interval first. Then the point
// closest to the cylinder axis in that interval decides the intersection.
function covered( [ x, y, z ], [ ex, ey, ez ], plot ) {
    const [ cx, cy, cz ] = plot.position;
    const [ nx, ny, nz ] = plot.normal;
    const scale = 1 / plot.size;
    const ax = ( x - cx ) * scale,
        ay = ( y - cy ) * scale,
        az = ( z - cz ) * scale;
    const dx = ( ex - x ) * scale,
        dy = ( ey - y ) * scale,
        dz = ( ez - z ) * scale;
    const height = ax * nx + ay * ny + az * nz;
    const rise = dx * nx + dy * ny + dz * nz;
    if ( ( height < -0.1 && rise <= 0 ) || ( height > 2.5 && rise >= 0 ) ) return false;
    const speed2 = dx * dx + dy * dy + dz * dz - rise * rise;
    const nearest = ( height * rise - ax * dx - ay * dy - az * dz ) / Math.max( 1e-9, speed2 );
    const limits = shells[ plot.site.building.shape ];
    for ( const [ radius, low, high ] of limits ) {
        let left = 0,
            right = 1;
        if ( Math.abs( rise ) < 1e-8 ) {
            if ( height < low || height > high ) continue;
        } else {
            const a = ( low - height ) / rise,
                b = ( high - height ) / rise;
            left = Math.max( left, Math.min( a, b ) );
            right = Math.min( right, Math.max( a, b ) );
            if ( right < left ) continue;
        }
        const t = Math.min( right, Math.max( left, nearest ) );
        if (
            ( ax + dx * t ) ** 2 +
                ( ay + dy * t ) ** 2 +
                ( az + dz * t ) ** 2 -
                ( height + rise * t ) ** 2 <=
            radius * radius
        )
            return true;
    }
    return false;
}

// In the plane of the eye and the building axis, the tangent to the
// globe meets the axis at R / cos(angle past the horizon).
function hiddenHeight( radius, scale, cosine, distance ) {
    const rim = radius / distance;
    if ( cosine >= rim ) return 0;
    const tangent = rim * cosine + Math.sqrt( Math.max( 0, ( 1 - rim * rim ) * ( 1 - cosine * cosine ) ) );
    return tangent <= 0 ? Infinity : ( ( 1 / tangent - 1 ) * radius ) / scale;
}

export function orbitalTarget( plot, plots, eye, radius, distance, cosine ) {
    const { site, normal, size } = plot;
    const tower = site.building.shape === 'tower';
    const top = tower
        ? 1.94
        : site.section === 'numerical'
          ? 1.03
          : site.building.design === 'wings'
            ? 1.01
            : 1.22;
    const hidden = hiddenHeight( radius, size, cosine, distance );
    if ( hidden > top - 0.32 ) return;
    const low = Math.max( 0.42, hidden + 0.05 );
    const mid = Math.max( tower ? 0.91 : 0.66, ( hidden + top ) / 2 );
    // Prefer the center of the visible facade. At a grazing angle the
    // roof, or the foot of the building, can offer a clearer target.
    for ( const height of [ mid, top, low ] ) {
        const target = normal.map( ( n ) => n * ( radius + height * size ) );
        if ( !plots.some( ( other ) => plot !== other && covered( target, eye, other ) ) ) return target;
    }
}
