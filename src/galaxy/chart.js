import { cameraDistance, rotate } from './layout.js';
import { geology, ringOrientation, terrainFor, terrainLattice, terrainSeed } from './worlds.js';

// A vector chart keeps the globe legible on devices without WebGL 2. Sample
// the low octaves of the material in planet.frag once per visit to a surface.
let field;
const mix = ( a, b, t ) => a + ( b - a ) * t;
const fade = ( t ) => t * t * ( 3 - 2 * t );
const at = ( x, y ) => field[ ( x & 255 ) + ( ( y & 255 ) << 8 ) ] / 255;
function slice( x, y, a, b ) {
    return mix( mix( at( x, y ), at( x + 1, y ), a ), mix( at( x, y + 1 ), at( x + 1, y + 1 ), a ), b );
}
function noise( x, y, z ) {
    const i = Math.floor( x ),
        j = Math.floor( y ),
        k = Math.floor( z );
    const u = i + k * 37,
        v = j + k * 17;
    const a = fade( x - i ),
        b = fade( y - j );
    return mix( slice( u, v, a, b ), slice( u + 37, v + 17, a, b ), fade( z - k ) );
}
export function noiseSampler() {
    field ??= terrainLattice();
    return noise;
}
function terrain( x, y, z ) {
    let value = 0.515,
        weight = 0.512;
    for ( let i = 0; i < 4; i++ ) {
        value += weight * ( noise( x, y, z ) - 0.5 );
        const last = x;
        x = y * 2.035 + 5.4;
        y = z * 2.035 + 3.1;
        z = last * 2.035 + 1.7;
        weight *= 0.512;
    }
    return value;
}
function altitude( x, y, z, seed, bands ) {
    const a = x * 3.4 + seed,
        b = y * 3.4 + seed * 0.32,
        c = z * 3.4 + 0.65;
    const warp = terrain( a * 0.84, b * 0.84, c * 0.84 );
    if ( bands ) return 0.47 + 0.28 * Math.sin( y * 37 + warp * 6 + 0.87 );
    const shift = ( warp - 0.5 ) * 1.37;
    const polar = Math.abs( y ) + ( warp - 0.5 ) * 0.43;
    return terrain( a + shift, b + shift, c + shift ) + Math.max( 0, polar - 0.79 );
}

export function heightSampler( seed ) {
    field ??= terrainLattice();
    const bands = terrainFor( seed ) === geology.bands;
    const offset = terrainSeed( seed );
    return ( x, y, z ) => altitude( x, y, z, offset, bands );
}

// Share intersections between adjacent cells so no seam appears on zoom.
export function contours( faces, points, heights, level, spherical = true ) {
    const cuts = new Map();
    const count = heights.length;
    function cut( i, j ) {
        const key = Math.min( i, j ) * count + Math.max( i, j );
        if ( !cuts.has( key ) ) {
            const t = ( level - heights[ i ] ) / ( heights[ j ] - heights[ i ] );
            const p = points[ i ].map( ( x, k ) => mix( x, points[ j ][ k ], t ) );
            const length = spherical ? Math.hypot( ...p ) : 1;
            cuts.set( key, points.push( p.map( ( x ) => x / length ) ) - 1 );
        }
        return cuts.get( key );
    }
    const cells = [];
    for ( const face of faces ) {
        let previous = face.at( -1 );
        const corners = [];
        for ( const i of face ) {
            const high = heights[ i ] >= level;
            if ( high !== heights[ previous ] >= level ) corners.push( cut( previous, i ) );
            if ( high ) corners.push( i );
            previous = i;
        }
        if ( corners.length ) cells.push( corners );
    }
    return cells;
}

export function reliefChart( seed ) {
    const bands = terrainFor( seed ) === geology.bands;
    const n = 72,
        m = bands ? 72 : 36;
    const points = [],
        faces = [],
        grid = [];
    const index = ( i, j ) => ( i % n ) + j * n;
    for ( let j = 0; j <= m; j++ ) {
        const lat = Math.PI * ( j / m - 0.5 );
        for ( let i = 0; i < n; i++ ) {
            const lon = ( 2 * Math.PI * i ) / n;
            const r = Math.cos( lat );
            points.push( [ r * Math.sin( lon ), Math.sin( lat ), r * Math.cos( lon ) ] );
            if ( j === m ) continue;
            const a = index( i, j ),
                b = index( i + 1, j ),
                c = index( i + 1, j + 1 ),
                d = index( i, j + 1 );
            faces.push( [ a, b, c, d ] );
            if ( j && j % ( m / 12 ) === 0 ) grid.push( [ a, b ] );
            if ( i % ( n / 24 ) === 0 ) grid.push( [ a, d ] );
        }
    }
    const height = heightSampler( seed );
    const heights = points.map( ( [ x, y, z ] ) => height( x, y, z ) );
    const land = contours( faces, points, heights, 0.495 );
    const ice = contours( faces, points, heights, 0.628 );
    return { points, land, ice, grid };
}

// The surface view always puts the center of the globe at the origin.
// Work at a fixed SVG radius. Pans and changes of zoom only move the group.
export function horizon( layout ) {
    return layout.bodies[ 0 ].radius / cameraDistance( layout.width, layout.height );
}
export function projectChart( chart, fraction, yaw, pitch ) {
    const pose = { yaw, pitch };
    const unit = 256 * Math.sqrt( 1 - fraction * fraction );
    const visible = [],
        xy = [];
    for ( const p of chart.points ) {
        const [ x, y, z ] = rotate( p, pose );
        const scale = unit / ( 1 - z * fraction );
        visible.push( z >= fraction );
        xy.push( Math.round( x * scale * 10 ) / 10 + ' ' + Math.round( -y * scale * 10 ) / 10 );
    }
    function path( cells, close ) {
        let value = '';
        for ( const cell of cells ) {
            if ( !cell.some( ( i ) => visible[ i ] ) ) continue;
            let prefix = 'M';
            for ( const i of cell ) {
                value += prefix + xy[ i ];
                prefix = ' ';
            }
            if ( close ) value += 'Z';
        }
        return value;
    }
    return {
        land: path( chart.land, true ),
        ice: path( chart.ice, true ),
        grid: path( chart.grid, false ),
    };
}

// Split the ring at the plane through the planet. Draw the far half first
// and the near half last. This works when a drag turns a ring edge on.
export function projectedRing( body, layout, pose ) {
    const { tilt, roll } = ringOrientation( body.seed, layout );
    const a = Math.cos( roll ),
        b = Math.sin( roll ),
        c = Math.cos( tilt );
    const orient = ( vector ) =>
        pose.eye
            ? [ pose.right, pose.up, pose.back ].map( ( axis ) =>
                  axis.reduce( ( sum, n, i ) => sum + n * vector[ i ], 0 ),
              )
            : rotate( vector, pose );
    const u = orient( [ a, b, 0 ] );
    const v = orient( [ -b * c, a * c, Math.sin( tilt ) ] );
    const center = pose.eye ? body.position.map( ( n, i ) => n - pose.eye[ i ] ) : body.position;
    const [ x, y, z ] = orient( center );
    const distance = pose.eye ? -z : cameraDistance( layout.width, layout.height ) - z;
    if ( distance <= body.radius * 1.66 ) return [];
    const depth = ( [ i, j, k ] ) => k * distance - i * x - j * y;
    const start = Math.atan2( -depth( u ), depth( v ) );
    function arc( angle, radius ) {
        const steps = body.r < 24 ? 16 : 64;
        let path = '';
        for ( let i = 0; i <= steps; i++ ) {
            const t = angle + ( Math.PI * i ) / steps;
            const r = radius * Math.cos( t ),
                s = radius * Math.sin( t );
            const w = ( r * u[ 2 ] + s * v[ 2 ] ) / distance;
            const scale = 1 / ( 1 - body.radius * w );
            const px = ( r * u[ 0 ] + s * v[ 0 ] + x * w ) * scale;
            const py = ( r * u[ 1 ] + s * v[ 1 ] + y * w ) * -scale;
            path += ( i ? ' ' : 'M' ) + px.toFixed( 4 ) + ' ' + py.toFixed( 4 );
        }
        return path;
    }
    const radii = body.r < 24 ? [ 1.43 ] : [ 1.326, 1.52, 1.615 ];
    return radii.map( ( radius, i ) => ( {
        width: [ 0.21, 0.084, 0.059 ][ i ],
        opacity: [ 0.44, 0.28, 0.48 ][ i ],
        near: arc( start, radius ),
        far: arc( start + Math.PI, radius ),
    } ) );
}
