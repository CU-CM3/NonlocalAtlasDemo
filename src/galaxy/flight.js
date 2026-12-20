import { clamp, project } from './layout.js';

function subject( scene ) {
    if ( [ 'surface', 'neighbors', 'linked', 'system' ].includes( scene.level ) ) return scene.bodies[ 0 ];
}

// Use the same planet or star as the optical center of the transition in both
// directions. Its key survives a filter, a new atlas instance and a resize.
function subjects( before, after ) {
    const next = subject( after );
    const origin = next && before.bodies.find( ( body ) => body.key === next.key );
    if ( origin ) return [ origin, next ];
    const last = subject( before );
    const destination = last && after.bodies.find( ( body ) => body.key === last.key );
    return destination ? [ last, destination ] : [];
}

function centered( pose, { layout, position }, x, y ) {
    const anchor = project( position, layout, pose );
    pose.x += ( x - anchor.x ) / layout.width;
    pose.y += ( y - anchor.y ) / layout.height;
    return pose;
}

export function approach( before, after, current, goal ) {
    if ( after.landed ) {
        const plot = after.sites.find( ( item ) => item.key === goal.follows );
        const follow = { layout: after, position: plot?.centerPoint || [ 0, 0, 0 ] };
        const start = { ...goal, zoom: 0.67, pitch: 1.32, yaw: goal.yaw - 0.39, x: 0, y: 0 };
        return { start, follow };
    }
    if ( before.landed && after.level === 'surface' )
        return { start: { ...goal, zoom: Math.min( 6, goal.zoom * 2.7 ), yaw: goal.yaw - 0.33 } };
    const [ a, b ] = subjects( before, after );
    if ( !a ) {
        // Two consecutive papers on a reading path can have no common body.
        return { start: { ...goal, zoom: Math.min( 5, goal.zoom * 1.19 ), yaw: goal.yaw - 0.22 } };
    }
    const follow = { layout: after, position: b.position };
    const old = project( a.position, before, current );
    const start = {
        zoom: 1,
        x: 0,
        y: 0,
        yaw: current.yaw + ( a.system ? 0.2 : 0 ),
        pitch: current.pitch,
    };
    const target = project( b.position, after, start );
    const ratio = ( old.scale * a.radius ) / ( target.scale * b.radius );
    // A surface is typically 10 to 40 times larger than its orbit marker.
    // Match that size on departure as well as on approach. Manual zoom still
    // uses the ordinary limits in boundedCamera.
    start.zoom = clamp( ratio, a.system ? 0.28 : 0.025, 40 );
    // A side panel may now cover the original position. Start at the nearest
    // visible edge instead of rescaling every old point to the smaller map.
    const margin = Math.min( 0.16 * Math.min( after.width, after.height ), old.scale * a.radius + 9 );
    const x = clamp( old.x, margin, after.width - margin );
    const y = clamp( old.y, margin, after.height - margin );
    return { start: centered( start, follow, x, y ), follow };
}

// Suppress labels until their targets have room to separate. A user can
// return to an already magnified or distant camera.
export function labelOpacity( zoom, destination ) {
    const relative = zoom / Math.min( 1, destination );
    const near = clamp( ( 8 - zoom ) / 3, 0, 1 );
    const far = clamp( ( relative - 0.44 ) / 0.42, 0, 1 );
    return Math.min( near, far );
}

// Keep the selected body on the intended screen path even as the camera
// rotates around it. Interpolate log zoom for a steady change of scale.
export function flightPath( start, goal, follow ) {
    const angle = goal.yaw - start.yaw;
    const turn = Math.atan2( Math.sin( angle ), Math.cos( angle ) );
    const from = follow && project( follow.position, follow.layout, start );
    const to = follow && project( follow.position, follow.layout, goal );
    return ( t ) => {
        const mix = ( a, b ) => a + ( b - a ) * t;
        const pose = {
            yaw: start.yaw + turn * t,
            pitch: mix( start.pitch, goal.pitch ),
            x: mix( start.x, goal.x ),
            y: mix( start.y, goal.y ),
            zoom: start.zoom * ( goal.zoom / start.zoom ) ** t,
        };
        return follow ? centered( pose, follow, mix( from.x, to.x ), mix( from.y, to.y ) ) : pose;
    };
}
