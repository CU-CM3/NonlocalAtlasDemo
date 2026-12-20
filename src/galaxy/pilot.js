import { cameraDistance, clamp, sceneLayout } from './layout.js';

import { dot, cross, diff, unit, mix, flightPoint } from './flightProjection.js';
import { flightTargets } from './flightTargets.js';
export { flightPoint };
// Use one copy of the full orrery. Keep its coordinates fixed on resize.
// Nearby papers and stars remain in view as the camera passes between them.
export function flightSpace( atlas, width, height ) {
    const { bodies } = sceneLayout( atlas, { level: 'galaxy' }, 1440, 744 );
    return { level: 'fly', bodies, width, height, sites: [], orbits: [] };
}

export function flightPose( course, progress ) {
    const { width, height, departure, arrival, back, right, up, x, y, focal } = course;
    // Grow the destination at a steady apparent rate as the gap closes.
    const t = clamp( progress, 0, 1 );
    const ratio = course.startDepth / course.endDepth;
    const fraction = Math.abs( ratio - 1 ) < 0.001 ? t : ( ratio - ratio ** ( 1 - t ) ) / ( ratio - 1 );
    return {
        eye: mix( departure, arrival, 1 - fraction, fraction ),
        origin: course.from.position,
        destination: course.to.position,
        fraction,
        back,
        right,
        up,
        focal,
        x: x * ( 1 - t ),
        y: y * ( 1 - t ),
        zoom: focal / cameraDistance( width, height ),
        yaw: -Math.atan2( back[ 0 ], back[ 2 ] ),
        pitch: Math.asin( clamp( back[ 1 ], -1, 1 ) ),
    };
}

function segmentDistance( x, y, i, j, u, v ) {
    const dx = u - i,
        dy = v - j;
    const n = dx * dx + dy * dy;
    const t = n ? clamp( ( ( x - i ) * dx + ( y - j ) * dy ) / n, 0, 1 ) : 0;
    return ( x - i - t * dx ) ** 2 + ( y - j - t * dy ) ** 2;
}

// In a plane through A, B and the eye, B sweeps out a triangle of sight
// lines as the eye moves. Test the whole triangle, including its edges.
function sightDistance( x, y, a, b, u, v, length ) {
    if (
        y >= 0 &&
        ( x - a ) * ( v - b ) >= ( y - b ) * ( u - a ) &&
        ( x - length ) * b >= y * ( a - length ) &&
        ( x - length ) * v <= y * ( u - length )
    )
        return 0;
    return Math.min(
        segmentDistance( x, y, a, b, u, v ),
        segmentDistance( x, y, length, 0, a, b ),
        segmentDistance( x, y, length, 0, u, v ),
    );
}

// Different views around the same chord give exactly the same two screen
// anchors. Favor a clear approach and enough sky behind the two markers.
function merit( plan, offset, axis, cos, sin, far, near ) {
    const { bodies, direction, length, focal, from, to, width, height } = plan;
    const a = ( -cos + plan.skew * sin ) * far,
        b = ( sin + plan.skew * cos ) * far,
        u = length - cos * near,
        v = sin * near;
    const short = Math.min( width, height );
    const eye = flightPose( plan, 0 );
    const start = flightPoint( plan, eye, from );
    const end = flightPoint( plan, eye, to );
    let sky = 0;
    let risk = 0;
    for ( const p of [ start, end ] ) {
        const gap = Math.min( p.x, width - p.x, p.y, height - p.y ) - p.r * ( p.ring ? 1.68 : 1.04 );
        risk += Math.max( 0, 7 - gap ) * 4e4;
    }
    const opening = Math.hypot( end.x - start.x, end.y - start.y );
    const ideal = Math.min( 0.42 * Math.max( width, height ), 1.3 * short );
    const padding = Math.min( 5, short * 0.017 );
    risk += Math.max( 0, 1 - opening / ideal ) * 1500;
    risk += Math.max( 0, 62 - opening + Math.max( start.r, 13 ) + Math.max( end.r, 13 ) ) * 600;
    risk += Math.max( 0, 20 - start.r ) * 32;
    for ( const body of bodies ) {
        const delta = diff( body.position, from.position );
        const x = dot( delta, direction ),
            y = dot( delta, offset ),
            z = dot( delta, axis );
        const r = body.radius * ( body.ring ? 1.72 : 1.1 );
        const margin = z * z + segmentDistance( x, y, a, b, u, v );
        risk += Math.max( 0, 3 - margin / ( r * r ) ) * 1e5;
        if ( body === from || body === to ) continue;
        const sight = z * z + sightDistance( x, y, a, b, u, v, length );
        const clear = r + to.radius * 1.2;
        risk += Math.max( 0, 1 - sight / ( clear * clear ) ) * 2e5;
        const point = flightPoint( plan, eye, body );
        if ( !point ) continue;
        const radius = ( focal * r ) / Math.sqrt( Math.max( 1, point.z * point.z - r * r ) );
        const edge = Math.min( point.x, point.y, width - point.x, height - point.y );
        if ( edge < -radius * 2 ) continue;
        const distance = ( p ) =>
            Math.sqrt( ( p.x - point.x ) ** 2 + ( p.y - point.y ) ** 2 ) -
            ( p.r * ( p.ring ? 1.68 : 1.2 ) + radius );
        const gap = Math.min( distance( start ), distance( end ) );
        risk += Math.max( 0, ( padding - gap ) / short ) * 5e4;
        risk += Math.max( 0, 1.5 - gap ) * 900;
        risk += Math.max( 0, Math.min( radius, radius + edge ) / short - 0.105 ) * 800;
        if ( edge > radius * 1.3 && gap > padding )
            sky += body.system ? 9 : Math.min( 1.2, point.r / 9 );
    }
    return Math.min( 25, sky ) + 4 * plan.up[ 1 ] - risk;
}

export function flightCourse( layout, leg ) {
    const { width, height, bodies } = layout;
    const from = bodies.find( ( b ) => b.planet?.id === leg.from );
    const to = bodies.find( ( b ) => b.planet?.id === leg.to );
    const chord = diff( to.position, from.position );
    const length = Math.sqrt( dot( chord, chord ) );
    const direction = unit( chord );
    const normal = unit( cross( direction, Math.abs( direction[ 1 ] ) < 0.92 ? [ 0, 1, 0 ] : [ 0, 0, 1 ] ) );
    const tangent = cross( direction, normal );
    const short = Math.min( width, height );
    const focal = Math.max( width, height ) * 1.18;
    const portrait = height > width;
    const dx = width * ( portrait ? 0.37 : 0.56 );
    const dy = height * ( portrait ? 0.52 : 0.234 );
    const span = Math.hypot( dx, dy );
    const ideal = Math.min(
        clamp( ( 1.06 * span * from.radius ) / length, short * 0.132, short * 0.175 ),
        ( short * 0.175 * from.radius ) / to.radius,
    );
    let best;
    for ( const factor of [ 1, 0.89, 0.76, 0.62, 0.5, 0.405, 0.33, 0.22, 0.14 ] ) {
        const radius = ideal * factor;
        const far = ( focal * from.radius ) / radius;
        const near = ( focal * to.radius ) / ( short * 0.229 );
        const reach = Math.min( span, ( 0.894 * length * focal ) / far );

        // Solve L sin(theta) / (D + L cos(theta) / 2) = screen span / focal length.
        const skew = ( 0.5 * reach ) / focal;
        const bearing = Math.atan( skew );
        const angle = bearing + Math.asin( ( 2 * far * Math.sin( bearing ) ) / length );
        const cos = Math.cos( angle ),
            sin = Math.sin( angle );
        const marginA = Math.max( 14, 9 + radius * ( from.ring ? 1.68 : 1.04 ) );
        const marginB = Math.max(
            14,
            9 + ( ( focal * to.radius ) / ( far + length * cos ) ) * ( to.ring ? 1.68 : 1.04 ),
        );
        const offsetFor = ( delta, size ) =>
            clamp( ( size - delta ) * 0.5, marginA, size - delta - marginB ) / size - 0.5;
        const x = offsetFor( ( dx * reach ) / span, width ) + ( dx * reach ) / ( 2 * span * width );
        const y = -offsetFor( ( dy * reach ) / span, height ) - ( dy * reach ) / ( 2 * span * height );
        for ( let i = 0; i < 48; i++ ) {
            const phase = ( i * Math.PI ) / 24;
            const offset = mix( normal, tangent, Math.cos( phase ), Math.sin( phase ) );
            const back = mix( direction, offset, -cos, sin );
            const along = mix( direction, offset, sin, cos );
            const axis = cross( back, along );
            const right = mix( along, axis, dx / span, -dy / span );
            const up = mix( along, axis, dy / span, dx / span );
            const departure = mix( mix( from.position, back, 1, far ), along, 1, skew * far );
            const arrival = mix( to.position, back, 1, near );
            const route = {
                width,
                height,
                bodies,
                from,
                to,
                length,
                direction,
                focal,
                x,
                y,
                skew,
                departure,
                arrival,
                back,
                right,
                up,
                startDepth: far + length * cos,
                endDepth: near,
            };
            let score = merit( route, offset, axis, cos, sin, far, near ) - ( 1 - factor ) * 450;
            if ( best && score <= best.score ) continue;
            // Use the projected buttons and curves when they can improve
            // the current plan. A clean map cannot offset an unsafe approach.
            const cards = flightTargets( layout, route, leg, flightPose( route, 0 ), 0 );
            score -= Math.min( 8000, cards.cost );
            if ( !best || score > best.score ) best = { ...route, score };
        }
        if ( best.score >= -16 ) break;
    }
    return best;
}

// Interpolate camera frames about a common planet. A single rotation keeps
// the local axes orthogonal through steep turns and across the yaw seam.
function spin( frame, axis, angle ) {
    const sin = Math.sin( angle ),
        cos = Math.cos( angle );
    const turn = ( v ) => mix( mix( v, cross( axis, v ), cos, sin ), axis, 1, dot( axis, v ) * ( 1 - cos ) );
    return { right: turn( frame.right ), up: turn( frame.up ), back: turn( frame.back ) };
}

function rotation( start, end ) {
    let v = [ 0, 0, 0 ],
        trace = 0,
        steady = v;
    for ( const key of [ 'right', 'up', 'back' ] ) {
        trace += dot( start[ key ], end[ key ] );
        v = mix( v, cross( start[ key ], end[ key ] ), 1, 1 );
        const sum = mix( start[ key ], end[ key ], 1, 1 );
        if ( dot( sum, sum ) > dot( steady, steady ) ) steady = sum;
    }
    // The cross products vanish at half a revolution. The largest sum
    // still points along the axis in that case.
    return {
        axis: unit( dot( v, v ) < 1e-16 ? steady : v ),
        angle: Math.acos( clamp( ( trace - 1 ) / 2, -1, 1 ) ),
    };
}

// Test the entire swept arc. The dot product with a fixed obstacle takes
// the form k + a cos(t) + b sin(t). Its maximum is at one of the ends
// or at atan2(b,a). Move inside the nearest obstruction before turning.
function orbitLimit( course, direction, axis, angle ) {
    const center = course.from;
    let limit = Infinity;
    for ( const body of course.bodies ) {
        if ( body === center ) continue;
        const delta = diff( body.position, center.position );
        const k = dot( delta, axis ) * dot( axis, direction );
        const a = dot( delta, direction ) - k;
        const b = dot( delta, cross( axis, direction ) );
        const peak = Math.atan2( b, a );
        const near =
            k +
            ( peak >= 0 && peak <= angle
                ? Math.hypot( a, b )
                : Math.max( a, a * Math.cos( angle ) + b * Math.sin( angle ) ) );
        const distance = dot( delta, delta );
        const radius = body.radius * ( body.ring ? 1.86 : 1.32 );
        if ( near > 0 && distance - near * near < ( radius + center.radius * 1.4 ) ** 2 )
            limit = Math.min( limit, Math.sqrt( distance ) - radius );
    }
    return Math.max( center.radius * 1.96, limit );
}

export function flightTurn( previous, next ) {
    if ( previous.to !== next.from ) return;
    const begin = flightPose( previous, 1 );
    const end = flightPose( next, 0 );
    const { width, height, focal, from } = next;
    const offset = diff( end.eye, from.position );
    const radius = Math.sqrt( dot( offset, offset ) );
    const radial = unit( offset );
    const correction = Math.atan( next.skew );
    const tilt = unit( cross( end.back, radial ) );
    const facing = spin( end, tilt, correction );
    const { axis, angle } = rotation( begin, facing );
    const inside = Math.min( previous.endDepth, radius, orbitLimit( next, begin.back, axis, angle ) );
    const lens = Math.min( focal, ( 0.27 * Math.min( width, height ) * inside ) / from.radius );
    const approach = Math.log( previous.endDepth / inside );
    const pullBack = Math.log( radius / inside );
    const first = Math.min( 0.22, approach * 0.23 );
    const last = 1 - Math.min( 0.44, 0.249 + pullBack * 0.06 );
    const ease = ( value ) => {
        const t = clamp( value, 0, 1 );
        return t * t * ( 3 - 2 * t );
    };
    return {
        duration: Math.round( 940 + angle * 490 + 370 * ( approach + pullBack ) ),
        sample( t ) {
            const before = first ? 1 - ease( t / first ) : 0;
            const orbit = ease( ( t - first ) / ( last - first ) );
            const after = ease( ( t - last ) / ( 1 - last ) );
            const frame =
                t < last
                    ? spin( begin, axis, angle * orbit )
                    : spin( end, tilt, correction * ( 1 - after ) );
            const gap = inside * Math.exp( approach * before + pullBack * after );
            const length = lens * ( focal / lens ) ** ( before + after );
            const eye = mix( from.position, after ? radial : frame.back, 1, gap );
            return {
                ...end,
                ...frame,
                eye,
                focal: length,
                zoom: length / cameraDistance( width, height ),
                x: end.x * after,
                y: end.y * after,
                turn: t,
                yaw: -Math.atan2( frame.back[ 0 ], frame.back[ 2 ] ),
                pitch: Math.asin( clamp( frame.back[ 1 ], -1, 1 ) ),
            };
        },
    };
}
