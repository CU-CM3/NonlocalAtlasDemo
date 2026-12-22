import { surfacePairs } from './surfacePairs.js';

const cache = new WeakMap();
const golden = Math.PI * ( 3 - Math.sqrt( 5 ) );

const dot = ( a, b ) => a[ 0 ] * b[ 0 ] + a[ 1 ] * b[ 1 ] + a[ 2 ] * b[ 2 ];
const unit = ( [ x, y, z ] ) => {
    const r = Math.sqrt( x * x + y * y + z * z );
    return [ x / r, y / r, z / r ];
};

function lattice( i, n ) {
    const z = 1 - ( 2 * i + 1 ) / n;
    const r = Math.sqrt( 1 - z * z );
    return [ r * Math.cos( i * golden ), r * Math.sin( i * golden ), z ];
}

// Each pair pushes apart at short distances. Shared evidence in this
// paper adds attraction. The inverse square term keeps the plots separate,
// even for a dense group of results that all mention the same theorem.
function energy( points, pairs, forces ) {
    let sum = 0;
    for ( const { i, j, spring } of pairs ) {
        const a = points[ i ],
            b = points[ j ];
        const q = Math.max( 1e-7, 2 - 2 * dot( a, b ) );
        sum += 1 / q + spring * q;
        if ( !forces ) continue;
        const f = 1 / ( q * q ) - spring;
        for ( let k = 0; k < 3; k++ ) {
            const amount = ( a[ k ] - b[ k ] ) * f;
            forces[ i ][ k ] += amount;
            forces[ j ][ k ] -= amount;
        }
    }
    return sum;
}

// Start from several permutations of the same equal-area spiral.
// Take a step only along the tangent plane, then return to the sphere.
function settle( points, pairs ) {
    let step = 0.5 / points.length,
        value = Infinity;
    for ( let t = 0; t < 140; t++ ) {
        const forces = points.map( () => [ 0, 0, 0 ] );
        value = energy( points, pairs, forces );
        for ( const [ i, force ] of forces.entries() ) {
            const p = points[ i ],
                out = dot( p, force );
            for ( let k = 0; k < 3; k++ ) force[ k ] -= p[ k ] * out;
        }
        for ( ;; ) {
            const next = points.map( ( p, i ) => unit( p.map( ( x, k ) => x + forces[ i ][ k ] * step ) ) );
            const candidate = energy( next, pairs );
            if ( candidate < value ) {
                if ( value - candidate < 1e-8 * value ) return { value: candidate, points: next };
                points = next;
                value = candidate;
                step *= 1.25;
                break;
            }
            step *= 0.45;
            if ( step < 1e-8 ) return { value, points };
        }
    }
    return { value, points };
}

function distribute( sites, pairs, towers ) {
    const n = sites.length;
    // In a theorem index, several towers can refer to the same result.
    // Limit their attraction so the central label still has room to move.
    const strength = Math.min( towers ? 13 : Infinity, 1.1 + ( n / 5.6 ) ** 2 );
    const springs = pairs.map( ( { i, j, pull } ) => ( {
        i,
        j,
        spring: strength * pull ** 1.9 - 0.08,
    } ) );
    let best;
    for ( let trial = 0; trial < 4; trial++ ) {
        const order = sites.map( ( _, i ) => i );
        if ( trial ) {
            for ( let i = n - 1; i > 0; i-- ) {
                const j = Math.floor( ( ( ( i + 1 ) * ( trial + 0.25 ) * golden ) % 1 ) * ( i + 1 ) );
                [ order[ i ], order[ j ] ] = [ order[ j ], order[ i ] ];
            }
        }
        const candidate = settle(
            order.map( ( i ) => lattice( i, n ) ),
            springs,
        );
        if ( !best || candidate.value < best.value - 1e-6 ) best = candidate;
    }
    return best.points;
}

// Choose a single orientation for all screen sizes. Prefer a view that
// shows both kinds of results and keeps the strongest pairs together.
// This is a rigid rotation. It cannot change any distance on the globe.
function viewpoint( points, sites, pairs, towers ) {
    let best = -Infinity,
        view;
    const n = sites.length;
    // Towers are the tallest markers. Separate their roofs on small globes.
    const overlap = towers ? 24 : 12;
    for ( let i = 0; i < 377; i++ ) {
        const eye = lattice( i, 377 );
        const z = points.map( ( p ) => dot( p, eye ) );
        const front = z.map( ( d ) => d > 0.32 );
        const seen = front.filter( Boolean ).length;
        const rear = z.filter( ( d ) => d < -0.32 ).length;
        const groups = new Set( sites.filter( ( _, j ) => front[ j ] ).map( ( s ) => s.section ) );
        let score =
            6 * groups.size +
            3 * Math.min( seen, Math.ceil( n / 2 ) ) +
            2.5 * Math.min( rear, Math.floor( n / 2 ) );
        for ( const d of z ) score -= 4 * Math.max( 0, 0.43 - Math.abs( d ) );
        score += Math.min( 0, -0.74 - Math.min( ...z ) ) * 18;
        for ( const { i, j, pull } of pairs ) {
            const a = z[ i ],
                b = z[ j ];
            if ( front[ i ] && front[ j ] ) score += 16 * pull ** 2 * Math.min( a, b );
            if ( a < -0.32 && b < -0.32 ) score += 4 * pull ** 2 * Math.min( -a, -b );
            if ( a * b > 0 ) {
                // Avoid silhouettes that overlap on this side or its reverse.
                const gap = 2 - 2 * dot( points[ i ], points[ j ] ) - ( a - b ) ** 2;
                score -= overlap * Math.max( 0, 1 - gap / 0.151 ) ** 2;
            }
        }
        if ( score > best ) {
            best = score;
            view = eye;
        }
    }
    const [ x, y, z ] = view;
    const across = unit( [ z, 0, -x ] );
    const up = unit( [ -x * y, x * x + z * z, -y * z ] );
    return points.map( ( p ) => [ dot( p, across ), dot( p, up ), dot( p, view ) ] );
}

function orient( points, sites ) {
    let best = Infinity,
        normal;
    for ( let i = 0; i < 48; i++ ) {
        const c = Math.cos( ( i * Math.PI ) / 24 ),
            s = Math.sin( ( i * Math.PI ) / 24 );
        const next = points.map( ( [ x, y, z ] ) => [ c * x - s * y, s * x + c * y, z ] );
        let cost = 0;
        for ( const [ j, [ x, y, z ] ] of next.entries() ) {
            cost += 12 * y ** 14;
            const weight =
                sites[ j ].building.shape === 'tower'
                    ? 1
                    : sites[ j ].section === 'numerical'
                      ? 0.54
                      : 0.18;
            cost += weight * ( 1 + 0.75 * z ) * ( 0.33 * x - y );
        }
        if ( cost < best ) {
            best = cost;
            normal = next;
        }
    }
    return normal;
}

function locations( sites, pairs ) {
    if ( !sites.length ) return [];
    if ( sites.length === 1 ) return [ unit( [ -0.22, 0.52, 1 ] ) ];
    if ( sites.length === 2 ) {
        const angle = 1.03 - 0.62 * Math.sqrt( pairs[ 0 ].pull );
        return [ -1, 1 ].map( ( sign ) => [
            sign * Math.sin( angle ) * Math.cos( 0.33 ),
            -sign * Math.sin( angle ) * Math.sin( 0.33 ),
            Math.cos( angle ),
        ] );
    }
    const towers = sites.every( ( site ) => site.building.shape === 'tower' );
    const points = distribute( sites, pairs, towers );
    return orient( viewpoint( points, sites, pairs, towers ), sites );
}

// At the initial camera position the positive z axis is the prime meridian.
// Keep signed longitudes for the map and the downloadable source records.
export function coordinates( [ x, y, z ] ) {
    return {
        latitude: ( Math.atan2( y, Math.hypot( x, z ) ) * 180 ) / Math.PI,
        longitude: ( Math.atan2( x, z ) * 180 ) / Math.PI,
    };
}

// Lambert azimuthal equal-area projection, with a unit circle for each
// hemisphere. A half turn reverses east and keeps north at the top.
export function hemispherePoint( [ x, y, z ], side = z < 0 ? -1 : 1 ) {
    const scale = 1 / Math.sqrt( 1 + Math.abs( z ) );
    return { x: side * x * scale, y: -y * scale, side };
}

export function geography( planet ) {
    if ( cache.has( planet ) ) return cache.get( planet );
    const pairs = surfacePairs( planet );
    const normals = locations( planet.sites, pairs );
    for ( const pair of pairs ) {
        const cosine = dot( normals[ pair.i ], normals[ pair.j ] );
        pair.angle = ( Math.acos( Math.max( -1, Math.min( cosine, 1 ) ) ) * 180 ) / Math.PI;
    }
    const record = { normals, pairs };
    cache.set( planet, record );
    return record;
}
