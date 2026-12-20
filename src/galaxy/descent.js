import { cameraDistance, clamp, project, rotate } from './layout.js';

const mix = ( a, b, t ) => a + ( b - a ) * t;

function ease( value ) {
    const t = clamp( value, 0, 1 );
    return t * t * ( 3 - 2 * t );
}

function anchor( layout, pose, plot, height ) {
    const position = plot.position.map( ( p, i ) => p + height * plot.size * plot.normal[ i ] );
    const { x, y, z, scale } = project( position, layout, pose );
    const dx = x / layout.width - 0.5;
    const dy = y / layout.height - 0.5;
    const behind = !layout.landed && z < plot.size;
    return {
        position,
        pose,
        plot,
        x: dx,
        y: dy,
        radius: plot.size * scale,
        cost: Math.hypot( dx, dy ) + ( behind ? 2 : 0 ),
    };
}

// The globe and the street plan can have different numbers of rows. Use
// the same result as a landmark on both. If no result is open, prefer a
// shared building near the center in both views.
function landmark( globe, air, district, ground, code ) {
    let best;
    for ( const plot of globe.sites ) {
        const lot = district.sites.find( ( row ) => row.key === plot.key );
        if ( !lot ) continue;
        const height = lot.centerPoint[ 1 ] / lot.size;
        const a = anchor( globe, air, plot, height );
        const b = anchor( district, ground, lot, height );
        const cost = a.cost + b.cost;
        const pair = { a, b, cost, code: plot.key };
        if ( plot.key === code ) return pair;
        if ( !best || cost < best.cost ) best = pair;
    }
    return best;
}

function turn( from, to, fraction ) {
    const delta = to - from;
    return from + fraction * Math.atan2( Math.sin( delta ), Math.cos( delta ) );
}

// At the change of scale, both local frames have the same east, vertical,
// and south axes. Put the camera the same number of foundation radii away
// from each structure. Then the *entire* roof and facade, including the
// dish struts, coincide under perspective, not only their center points.
function follow( side, yaw, pitch, frame, alignment ) {
    const { width, height, distance, range, radius, x, y } = frame;
    const { pose, plot, position } = side;
    const camera = {
        yaw: turn( pose.yaw, yaw, alignment ),
        pitch: mix( pose.pitch, pitch, alignment ),
    };
    const [ u, v, w ] = rotate( position, camera );
    const shift = [ -u * alignment, -v * alignment, ( distance - range * plot.size - w ) * alignment ];
    const scale = radius / plot.size;
    return {
        ...camera,
        shift,
        x: x - ( ( u + shift[ 0 ] ) * scale ) / width,
        y: y + ( ( v + shift[ 1 ] ) * scale ) / height,
        zoom: ( scale * ( distance - w - shift[ 2 ] ) ) / distance,
    };
}

export function surfaceJourney( before, after, current, goal, code ) {
    if (
        before.level !== 'surface' ||
        after.level !== 'surface' ||
        !!before.landed === !!after.landed ||
        before.width !== after.width ||
        before.height !== after.height
    )
        return;
    const landing = !!after.landed;
    const [ globe, air, district, ground ] = landing
        ? [ before, current, after, goal ]
        : [ after, goal, before, current ];
    if ( globe.bodies[ 0 ]?.planet?.id !== district.landed.planet.id ) return;
    const match = landmark( globe, air, district, ground, code );
    if ( !match ) return;
    const { a, b } = match;
    const { width, height } = globe;
    const distance = cameraDistance( width, height );
    const range = clamp( ( 0.77 * distance ) / Math.max( a.plot.size, b.plot.size ), 11, 46 );
    const [ nx, ny, nz ] = a.plot.normal;
    const meridian = -Math.atan2( nx, nz );
    const latitude = Math.asin( ny );
    const close = match.code === code;
    const size = Math.min( width, height );
    const middle = Math.sqrt( a.radius * b.radius );
    const peak = close ? 1.04 : clamp( ( 0.128 * size ) / middle, 1.06, 2.38 );
    // A reverse flight follows the same geometry with the clock reversed.
    return ( progress ) => {
        const t = landing ? progress : 1 - progress;
        const f = ease( t );
        const lift = ease( t / 0.34 );
        const settle = ease( ( 1 - t ) / 0.34 );
        const center = ease( Math.min( t, 1 - t ) / 0.49 );
        const angle = close ? mix( 0.74, 0.84, f ) : mix( 0.25, 0.49, f );
        const radius = a.radius * ( b.radius / a.radius ) ** f * peak ** ( Math.sin( Math.PI * t ) ** 2 );
        const frame = {
            width,
            height,
            distance,
            range,
            radius,
            x: mix( a.x, b.x, f ) * ( 1 - center ),
            y: mix( mix( a.y, b.y, f ), -0.014, center ),
        };
        const amount = clamp( ( t - 0.34 ) / 0.32, 0, 1 );
        const orbit = amount < 1 && follow( a, meridian, latitude - angle, frame, lift );
        const street = amount > 0 && follow( b, 0, Math.PI / 2 - angle, frame, settle );
        return { orbit, street, amount, source: before, goal, code: match.code, radius };
    };
}
