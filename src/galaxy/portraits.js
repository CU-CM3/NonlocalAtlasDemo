import { heightSampler } from './chart.js';
import { geology, seedFor, terrainFor } from './worlds.js';

// Use the globe's height field and one light direction for all the
// small portraits. Omit the rings so readers can compare diameters.
const fit = ( x ) => Math.min( 1, Math.max( 0, x ) );
const mix = ( a, b, t ) => a + ( b - a ) * t;
const palette = ( hex ) => [ 1, 3, 5 ].map( ( i ) => Number.parseInt( hex.slice( i, i + 2 ), 16 ) );
export const pixels = 112;
const portraits = new WeakMap();

export function portrait( planet ) {
    if ( portraits.has( planet ) ) return portraits.get( planet );
    const seed = seedFor( planet.id );
    const height = heightSampler( seed );
    const kind = terrainFor( seed );
    const bands = kind === geology.bands;
    const [ sea, land, ice ] = planet.surface.map( palette );
    const rgba = new Uint8ClampedArray( pixels * pixels * 4 );
    const radius = pixels / 2;
    for ( let row = 0; row < pixels; row++ ) {
        const y = 1 - ( row + 0.5 ) / radius;
        for ( let col = 0; col < pixels; col++ ) {
            const x = ( col + 0.5 ) / radius - 1;
            const r2 = x * x + y * y;
            if ( r2 >= 1 + 1 / radius ) continue;
            const z = Math.sqrt( Math.max( 0, 1 - r2 ) );
            const offset = ( row * pixels + col ) * 4;
            const h = height( x, y, z );
            const coast = bands ? h : fit( ( h - 0.455 ) * 12 );
            const frost = kind === geology.ice ? 0.4 : 0;
            const snow = bands ? 0 : fit( ( h - 0.57 + frost * 0.17 ) * 4.6 );
            const light = -0.56 * x + 0.52 * y + 0.645 * z;
            const day = 0.27 + 0.84 * Math.sqrt( fit( light + 0.03 ) );
            const glint = 132 * ( 1 - coast ) * fit( 2 * light * z - 0.645 ) ** 38;
            const rim = ( 1 - z ) ** 2.4 * ( 0.31 + 0.56 * day );
            for ( let k = 0; k < 3; k++ ) {
                const rock = mix( land[ k ], ice[ k ], snow );
                const color = mix( sea[ k ] * ( 0.61 + h ), rock, coast );
                rgba[ offset + k ] = day * color + rim * ice[ k ] + glint;
            }
            rgba[ offset + 3 ] = 255 * fit( 0.5 + ( 1 - Math.sqrt( r2 ) ) * radius );
        }
    }
    portraits.set( planet, rgba );
    return rgba;
}
// Limit work on a long list to a few visible portraits in each frame.
const waiting = new Set();
let frame;

function flush() {
    const until = performance.now() + 5;
    for ( const draw of waiting ) {
        waiting.delete( draw );
        draw();
        if ( performance.now() >= until ) break;
    }
    frame = waiting.size ? requestAnimationFrame( flush ) : undefined;
}

export function showPortrait( canvas, planet ) {
    canvas.removeAttribute( 'data-ready' );
    function draw() {
        const ctx = canvas.getContext( '2d' );
        if ( !ctx ) return;
        ctx.putImageData( new ImageData( portrait( planet ), pixels, pixels ), 0, 0 );
        canvas.setAttribute( 'data-ready', '' );
    }
    let observer;
    function enqueue() {
        observer?.disconnect();
        waiting.add( draw );
        frame ??= requestAnimationFrame( flush );
    }
    if ( portraits.has( planet ) ) draw();
    else if ( typeof IntersectionObserver === 'undefined' ) enqueue();
    else {
        observer = new IntersectionObserver(
            ( [ entry ] ) => {
                if ( observer && entry.isIntersecting ) enqueue();
            },
            { rootMargin: '72px' },
        );
        observer.observe( canvas );
    }
    return () => {
        observer?.disconnect();
        observer = undefined;
        if ( waiting.delete( draw ) && !waiting.size ) {
            cancelAnimationFrame( frame );
            frame = undefined;
        }
    };
}
