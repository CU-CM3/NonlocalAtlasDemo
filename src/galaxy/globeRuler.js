import { cameraDistance, clamp, homeCamera, project, projectedSites } from './layout.js';
import { cross, dot, mix, unit } from './flightProjection.js';
import { fits } from './annotations.js';
import { orbitLabels } from './orbitLabels.js';

const radians = Math.PI / 180;

// Parameter on a great circle is angular distance. Even for two nearly
// opposite plots, its midpoint stays on the surface of the same planet.
export function greatCircle( { sites } ) {
    // Swapping the starting point must not flip the globe or its ruler.
    const [ a, b ] = sites[ 0 ].key < sites[ 1 ].key ? sites : [ sites[ 1 ], sites[ 0 ] ];
    const start = a.normal;
    const axis = cross( start, b.normal );
    const length = Math.hypot( ...axis );
    const angle = Math.atan2( length, dot( start, b.normal ) );
    const pole =
        length > 1e-10
            ? unit( axis )
            : unit( cross( start, Math.abs( start[ 1 ] ) < 0.8 ? [ 0, 1, 0 ] : [ 1, 0, 0 ] ) );
    const forward = cross( pole, start );
    const at = ( t ) => mix( start, forward, Math.cos( t ), Math.sin( t ) );
    return { angle, at, pole };
}

function roofDisks( layout, pose, pins ) {
    const disks = [];
    for ( const pin of pins ) {
        const tower = pin.site.building.shape === 'tower';
        const roof = tower ? 2.12 : pin.site.section === 'numerical' ? 1.29 : 1;
        const tip = mix( pin.position, pin.normal, 1, roof * pin.size );
        disks.push(
            { x: pin.x, y: pin.y, r: Math.max( 12, pin.r * 1.05 ) },
            { ...project( pin.position, layout, pose ), r: pin.r },
            { ...project( tip, layout, pose ), r: pin.r * ( tower ? 0.62 : 0.91 ) },
        );
    }
    return disks;
}

// Face the midpoint from a little to one side. Both towers are equally
// far from the horizon. A wider angle can include almost a whole world.
export function faceDistance( layout ) {
    const { width, height, bodies } = layout;
    const { angle, at, pole } = greatCircle( layout );
    const middle = at( angle / 2 );
    const tilt = 0.43 + angle * 0.13;
    // For an equatorial midpoint, tiny differences in roundoff can
    // otherwise put two browsers on opposite sides of the same planet.
    const side = middle[ 1 ] * pole[ 1 ] > 1e-10 ? -1 : 1;
    const [ x, y, z ] = mix( middle, pole, Math.cos( tilt ), side * Math.sin( tilt ) );
    const pose = {
        ...homeCamera,
        yaw: -Math.atan2( x, z ),
        pitch: clamp( Math.atan2( y, Math.hypot( x, z ) ), -1.46, 1.46 ),
    };
    const pins = projectedSites( layout, pose );
    const bounds = roofDisks( layout, pose, pins );
    for ( let i = 1; i < 20; i++ ) {
        const point = at( ( i * angle ) / 20 ).map( ( n ) => n * bodies[ 0 ].radius );
        bounds.push( { ...project( point, layout, pose ), r: 0 } );
    }
    const extent = ( name ) => {
        const a = Math.min( ...bounds.map( ( p ) => p[ name ] - p.r ) );
        const b = Math.max( ...bounds.map( ( p ) => p[ name ] + p.r ) );
        return { center: ( a + b ) / 2, span: b - a };
    };
    const u = extent( 'x' ),
        v = extent( 'y' );
    const short = Math.min( width, height );
    const edge = clamp( short * 0.09, 14, 60 );
    const roof = Math.max( ...pins.map( ( p ) => p.r ) );
    const zoom = clamp(
        Math.min(
            ( width - 2 * edge ) / u.span,
            ( height - 2 * edge ) / v.span,
            Math.max( short * 0.134, 15 ) / roof,
        ),
        0.6,
        5,
    );
    return {
        ...pose,
        follows: 'distance',
        x: zoom * ( 0.5 - u.center / width ),
        y: zoom * ( 0.5 - v.center / height ),
        zoom,
    };
}

function readout( layout, center, disks, points, tags ) {
    const { width, height } = layout;
    const obstacles = [
        ...disks.map( ( p ) => ( { ...p, r: p.r + 2 } ) ),
        ...tags.map( ( p ) => ( { ...p, w: p.w + 6, h: p.h + 6 } ) ),
    ];
    const occupied = [ ...obstacles, ...points ];
    let fallback;
    const sizes =
        Math.min( width, height ) < 200
            ? [ [ 62, 26 ] ]
            : [
                  [ 80, 32 ],
                  [ 62, 26 ],
              ];
    for ( const [ w, h ] of sizes ) {
        for ( const gap of [ 0, 16, 34, 58, 86 ] ) {
            const u = w / 2 + 16 + gap,
                v = h / 2 + 16 + gap;
            for ( const [ dx, dy ] of [
                [ 0, -v ],
                [ 0, v ],
                [ -u, 0 ],
                [ u, 0 ],
                [ -u, -v ],
                [ u, -v ],
                [ -u, v ],
                [ u, v ],
            ] ) {
                const x = clamp( center.x + dx, w / 2 + 5, width - w / 2 - 5 );
                const y = clamp( center.y + dy, h / 2 + 5, height - h / 2 - 5 );
                const box = { x, y, w, h };
                if ( !fits( box, layout, occupied ) ) continue;
                // Keep a leader only when it can reach the middle tick
                // without running through a roof or label.
                const length = Math.hypot( x - center.x, y - center.y );
                if ( length < 125 ) {
                    const n = Math.ceil( length / 4 );
                    let i = 1;
                    for ( ; i < n; i++ ) {
                        const p = {
                            x: x + ( ( center.x - x ) * i ) / n,
                            y: y + ( ( center.y - y ) * i ) / n,
                            w: 3,
                            h: 3,
                        };
                        if ( !fits( p, layout, obstacles ) ) break;
                    }
                    if ( i === n ) return { ...box, leader: true };
                }
                fallback ||= box;
            }
        }
    }
    return fallback;
}

const xy = ( p ) => p.x.toFixed( 1 ) + ',' + p.y.toFixed( 1 );
const clear = ( point, disks, gap ) =>
    disks.every( ( d ) => ( d.x - point.x ) ** 2 + ( d.y - point.y ) ** 2 >= ( d.r + gap ) ** 2 );

// The ruler has no arrowhead. Its ticks follow the original plot
// coordinates. Only draw the part above the visible limb of the planet.
export function globeRuler( layout, pose, pins ) {
    const disks = roofDisks( layout, pose, pins );
    const { angle, at } = greatCircle( layout );
    const radius = layout.bodies[ 0 ].radius;
    const height = radius + layout.sites[ 0 ].size * 0.48;
    const range = cameraDistance( layout.width, layout.height );
    const horizon = height * Math.cos( Math.acos( radius / range ) + Math.acos( radius / height ) );
    const point = ( t ) =>
        project(
            at( t ).map( ( n ) => n * height ),
            layout,
            pose,
        );
    const points = [],
        ticks = [],
        major = [];
    let path = '',
        open = false;
    const steps = 2 * Math.max( 24, Math.ceil( angle / ( 2 * radians ) ) );
    for ( let i = 0; i <= steps; i++ ) {
        const p = point( ( angle * i ) / steps );
        if ( p.z < horizon || !clear( p, disks, 4 ) ) {
            open = false;
            continue;
        }
        path += ( open ? 'L' : 'M' ) + xy( p );
        points.push( { ...p, r: 4 } );
        open = true;
    }
    let last;
    for ( let i = 5; i * radians < angle; i += 5 ) {
        const p = point( i * radians );
        if ( p.z < horizon || !clear( p, disks, 10 ) ) continue;
        if ( last && Math.hypot( p.x - last.x, p.y - last.y ) < 5 ) continue;
        const after = point( i * radians + 0.001 );
        const direction = Math.atan2( after.y - p.y, after.x - p.x );
        const reach = i % 15 ? 3.5 : 6;
        const dx = reach * Math.sin( direction ),
            dy = reach * Math.cos( direction );
        const line =
            'M' + xy( { x: p.x - dx, y: p.y + dy } ) + 'L' + xy( { x: p.x + dx, y: p.y - dy } );
        ( i % 15 ? ticks : major ).push( line );
        points.push( { ...p, r: reach + 2 } );
        last = p;
    }
    const tags = orbitLabels( layout, { ...pose, follows: false }, pins, null, null, points );
    const center = point( angle / 2 );
    const marker =
        pins.length === 2 && center.z >= horizon && clear( center, disks, 3 )
            ? readout( layout, center, disks, points, Object.values( tags ) )
            : null;
    return { tags, path, ticks: ticks.join( '' ), major: major.join( '' ), center, marker };
}
