import { contours, noiseSampler } from './chart.js';
import { platformGap } from './districts.js';
import { cameraDistance, clamp, rotate } from './layout.js';
import { geology, seedFor, terrainFor, terrainSeed } from './worlds.js';

export const waterline = -0.17;
const ridge = ( v ) => 1 - Math.abs( 2 * v - 1 );

function fade( x ) {
    const t = clamp( x, 0, 1 );
    return t * t * ( 3 - 2 * t );
}

function edge( x, z, [ a, b, w, h ] ) {
    const dx = Math.abs( x - a ) - w + 0.17;
    const dz = Math.abs( z - b ) - h + 0.17;
    return Math.hypot( Math.max( dx, 0 ), Math.max( dz, 0 ) ) + Math.min( 0, Math.max( dx, dz ) ) - 0.17;
}

// Evaluate the same seeded elevation field for both renderers. A low shelf
// under each district keeps entrances clear at shallow viewing angles.
export function groundSampler( { landed, sites } ) {
    const noise = noiseSampler();
    const id = seedFor( landed.planet.id );
    const seed = terrainSeed( id );
    const kind = terrainFor( id );
    const [ a, b ] = landed.zones;
    const lots = sites.map( ( { position: [ x, , z ], site } ) => [
        x / landed.unit,
        z / landed.unit,
        site.section,
    ] );
    return ( x, z ) => {
        const d = Math.min( edge( x, z, a ), b ? edge( x, z, b ) : Infinity );
        const warp = noise( x * 0.46, z * 0.46, seed + 0.32 );
        const curl = noise( z * 0.73, seed + 2.77, x * 0.73 );
        const u = x * 0.78 + 0.81 * ( warp - 0.5 );
        const v = z * 0.78 + 0.76 * ( curl - 0.5 );
        const depth = noise( u * 0.84, v * 0.84, seed + 0.75 );
        const r = ridge( noise( u * 1.87, v * 1.87, seed + 4.61 ) );
        const vein = ridge( noise( v * 3.91, seed + 1.27, u * 3.91 ) );
        const grain = noise( u * 7.13, v * 7.13, seed + 13.12 );
        let bed =
            0.72 * ( depth - 0.56 ) + 0.22 * ( r - 0.61 ) + 0.11 * ( vein - 0.6 ) + 0.057 * ( grain - 0.5 );
        if ( kind === geology.bands ) bed = bed * 0.58 + 0.079 * Math.sin( 5 * v + 5 * warp );
        if ( kind === geology.ice ) bed = bed * 0.86 + 0.031;
        if ( kind === geology.plateau ) bed = bed * 0.8 + 0.128 * fade( 0.49 + 7 * bed );
        const rim = d + 0.53 * ( warp - 0.5 ) + 0.29 * ( vein - 0.6 );
        const mesa = -0.136 + 0.079 * r + 0.021 * ( grain - 0.5 );
        const raw = mesa + ( waterline + bed - mesa ) * fade( ( rim + 0.19 ) / 0.73 );
        const y = Math.min( raw, -0.048 + 0.22 * Math.max( 0, d ) );
        // Distance to the nearest bevel sets the contact shadow. The map can
        // have any number of buildings without extra texture or uniform slots.
        let slab = 1;
        if ( d < 1 ) {
            for ( const [ i, j, section ] of lots )
                slab = Math.min( slab, platformGap( x - i, z - j, section ) );
        }
        return [ y, warp, slab ];
    };
}

// Concentrate vertices near the settlement. The outer strip reaches the horizon.
export function groundGrid( layout, segments ) {
    const extent = cameraDistance( layout.width, layout.height ) / layout.landed.unit;
    const sample = groundSampler( layout );
    const axis = Array.from( { length: segments + 1 }, ( _, i ) => {
        const u = ( 2 * i ) / segments - 1;
        const q = u * u;
        return extent * u * ( 0.49 + q * ( 0.76 + q * q * 1.54 ) );
    } );
    const n = 3 * axis.length ** 2;
    const vertices = new Float32Array( n );
    const relief = new Float32Array( n );
    let i = 0;
    for ( const z of axis ) {
        for ( const x of axis ) {
            const [ h, warp, slab ] = sample( x, z );
            vertices[ i ] = x;
            vertices[ i + 1 ] = Math.max( waterline, h );
            vertices[ i + 2 ] = z;
            relief[ i ] = h - waterline;
            relief[ i + 1 ] = warp;
            relief[ i + 2 ] = slab;
            i += 3;
        }
    }
    return { vertices, relief };
}

// A contour chart is cheaper to rotate on a device without WebGL.
export function districtChart( layout ) {
    const n = 38;
    const { vertices, relief } = groundGrid( layout, n );
    const points = [],
        heights = [],
        faces = [];
    for ( let i = 0; i < vertices.length; i += 3 ) {
        const k = i / 3;
        points.push( [ vertices[ i ], waterline, vertices[ i + 2 ] ] );
        heights.push( relief[ i ] );
        if ( k % ( n + 1 ) < n && k < n * ( n + 1 ) ) faces.push( [ k, k + 1, k + n + 2, k + n + 1 ] );
    }
    const bands = [ -0.065, 0, 0.095, 0.18 ].map( ( h ) => contours( faces, points, heights, h, false ) );
    return { points, bands };
}

export function districtContours( chart, layout, pose ) {
    const { width, height, landed } = layout;
    const d = cameraDistance( width, height );
    const xy = chart.points.map( ( point ) => {
        const [ x, y, z ] = rotate( point, pose );
        const s = ( pose.zoom * landed.unit ) / Math.max( 0.055, 1 - ( z * landed.unit ) / d );
        return (
            Math.round( 10 * ( width * ( 0.5 + pose.x ) + x * s ) ) / 10 +
            ' ' +
            Math.round( 10 * ( height * ( 0.5 + pose.y ) - y * s ) ) / 10
        );
    } );
    return chart.bands.map( ( cells ) =>
        cells.map( ( face ) => 'M' + face.map( ( i ) => xy[ i ] ).join( ' ' ) + 'Z' ).join( '' ),
    );
}
