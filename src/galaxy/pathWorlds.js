import { relativeSizes } from './planetSizes.js';

// A path can leave a paper and return to another building on it. Use one
// planet for each paper. Give consecutive planets adjacent positions.
function worlds( nodes ) {
    const groups = new Map();
    const runs = [];
    for ( const [ i, row ] of nodes.entries() ) {
        const p = row.planet;
        if ( !groups.has( p ) ) groups.set( p, { planet: p, stops: [], peers: new Set() } );
        const group = groups.get( p );
        group.stops.push( i );
        const last = runs.at( -1 );
        if ( last === group ) continue;
        if ( last ) {
            group.peers.add( last );
            last.peers.add( group );
        }
        runs.push( group );
    }
    const left = new Set( groups.values() );
    let next = runs.find( ( row ) => row.peers.size === 1 ) || runs[ 0 ];
    const order = [];
    while ( next ) {
        left.delete( next );
        order.push( next );
        next = [ ...next.peers ].find( ( p ) => left.has( p ) ) || left.values().next().value;
    }
    return order;
}

// Work in screen units. Leave more space for a larger planet. Use the
// long axis of a narrow view and fold the row on a nearly square screen.
function frames( groups, width, height ) {
    const span = Math.min( width, height );
    const run = Math.max( width, height );
    const n = groups.length;
    const ratio = relativeSizes( groups.map( ( group ) => group.planet ) );
    function add( index, u, v, r ) {
        const [ x, y ] = width >= height ? [ u, v ] : [ v, u ];
        Object.assign( groups[ index ], { x, y, r: r * ratio( groups[ index ].planet ) } );
    }
    if ( n === 1 ) return add( 0, 0, 0, 0.421 * span );
    if ( n === 2 || run >= 0.68 * n * span ) {
        const weights = groups.map( ( g ) => ratio( g.planet ) );
        const total = weights.reduce( ( sum, w ) => sum + w, 0 );
        const radius = Math.min( span * 0.392, ( run * 0.404 ) / total );
        let edge = -run / 2;
        weights.forEach( ( weight, i ) => {
            const slot = ( run * weight ) / total;
            add( i, edge + slot / 2, ( i % 2 ? 1 : -1 ) * span * 0.056, radius );
            edge += slot;
        } );
        return;
    }
    if ( n === 3 ) {
        const offset = 0.269 * run;
        const radius = 0.2 * span;
        add( 0, -offset, 0.17 * span, radius );
        add( 1, 0, -0.235 * span, radius );
        add( 2, offset, 0.17 * span, radius );
        return;
    }
    const cols = n === 4 ? 2 : Math.ceil( Math.sqrt( ( n * run ) / span ) );
    const rows = Math.ceil( n / cols );
    for ( let i = 0; i < n; i++ ) {
        const row = Math.floor( i / cols );
        const col = row % 2 ? cols - 1 - ( i % cols ) : i % cols;
        add(
            i,
            ( ( col + 0.5 ) / cols - 0.5 ) * run,
            ( ( row + 0.5 ) / rows - 0.5 ) * span,
            0.392 * Math.min( run / cols, span / rows ),
        );
    }
}

function plots( count, radius ) {
    if ( count === 1 ) return [ [ 0, 0 ] ];
    if ( count === 2 ) {
        // On a phone the two buildings on a small world still need
        // separate 24 px targets. Move them out toward the limb.
        const x = Math.max( 0.46, Math.min( 0.63, 15.5 / radius ) );
        return [
            [ -x, -0.09 ],
            [ x, 0.09 ],
        ];
    }
    if ( count === 3 )
        return [
            [ -0.52, 0.3 ],
            [ 0, -0.46 ],
            [ 0.52, 0.3 ],
        ];
    const cols = Math.ceil( Math.sqrt( count ) );
    const rows = Math.ceil( count / cols );
    const dx = Math.min( 0.94, 1.3 / ( cols - 1 ) );
    const dy = Math.min( 0.94, 1.3 / ( rows - 1 ) );
    const result = [];
    for ( let row = 0; row < rows; row++ ) {
        const len = Math.round( ( ( row + 1 ) * count ) / rows ) - result.length;
        for ( let j = 0; j < len; j++ ) {
            const x = ( j - ( len - 1 ) / 2 ) * ( row % 2 ? -1 : 1 );
            result.push( [ x * dx, ( row - ( rows - 1 ) / 2 ) * dy ] );
        }
    }
    return result;
}

function choices( group ) {
    const pattern = plots( group.stops.length, group.r );
    const n = pattern.length === 1 ? 1 : 8;
    return Array.from( { length: n }, ( _, i ) =>
        pattern.map( ( pair ) => {
            const [ x, y ] = i & 1 ? [ pair[ 1 ], pair[ 0 ] ] : pair;
            return {
                x: group.x + x * group.r * ( i & 2 ? -1 : 1 ),
                y: group.y + y * group.r * ( i & 4 ? -1 : 1 ),
            };
        } ),
    );
}

// Prefer short connections that clear the other buildings. The order of
// the stops is fixed. Only rotate or reflect each group of plots.
function cost( points ) {
    let total = 0;
    for ( let i = 1; i < points.length; i++ ) {
        const a = points[ i - 1 ],
            b = points[ i ];
        const dx = b.x - a.x,
            dy = b.y - a.y;
        const length = Math.hypot( dx, dy );
        total += length;
        for ( const p of points ) {
            if ( p === a || p === b ) continue;
            const x = p.x - a.x,
                y = p.y - a.y;
            const dot = ( dx * x + dy * y ) / length;
            if ( dot <= 0 || dot >= length ) continue;
            const gap = Math.abs( x * dy - y * dx ) / length;
            total += Math.max( 0, p.gap * 0.82 - gap ) * 8;
        }
    }
    return total;
}

function arrange( groups, n ) {
    const points = new Array( n );
    const variants = groups.map( choices );
    let best = Infinity,
        selected;
    // All current paths have at most two planets with multiple buildings.
    // Bound the work for longer paths in future editions of the Atlas.
    let budget = 512;
    function search( i ) {
        if ( i === groups.length ) {
            const score = cost( points );
            if ( score + 0.01 < best ) {
                best = score;
                selected = points.slice();
            }
            budget--;
            return;
        }
        const group = groups[ i ];
        for ( const row of variants[ i ] ) {
            if ( !budget ) break;
            group.stops.forEach( ( idx, j ) => {
                points[ idx ] = row[ j ];
            } );
            search( i + 1 );
        }
    }
    for ( const [ i, group ] of groups.entries() ) {
        const gap = Math.min(
            group.r,
            ...variants[ i ][ 0 ].flatMap( ( a, j, row ) =>
                row.slice( j + 1 ).map( ( b ) => Math.hypot( a.x - b.x, a.y - b.y ) ),
            ),
        );
        for ( const row of variants[ i ] ) for ( const point of row ) point.gap = gap;
    }
    search( 0 );
    return selected;
}

// Intersect the camera ray with the sphere at the height of the building's
// hit point. This keeps even the outermost plots at their planned positions.
function normalAt( group, point, radius, distance ) {
    const x = point.x / distance,
        y = -point.y / distance;
    const u = point.x - group.x,
        v = group.y - point.y;
    const a = 1 + x * x + y * y;
    const b = x * u + y * v;
    const c = u * u + v * v - radius * radius;
    const t = ( b + Math.sqrt( b * b - a * c ) ) / a;
    return [ ( u - x * t ) / radius, ( v - y * t ) / radius, t / radius ];
}

export function pathWorlds( layout, path, distance, hitHeight, bodyFor ) {
    const { width, height } = layout;
    const groups = worlds( path.nodes );
    frames( groups, width, height );
    const points = arrange( groups, path.nodes.length );
    for ( const [ i, group ] of groups.entries() ) {
        const { planet, stops, x, y, r } = group;
        const z = groups.length === 1 ? 0 : Math.min( width, height ) * 0.086 * ( i % 2 ? -1 : 1 );
        const scale = 1 - z / distance;
        const center = [ x * scale, -y * scale, z ];
        const body = bodyFor( planet, center, r * scale );
        layout.bodies.push( body );
        for ( const step of stops ) {
            const point = points[ step ];
            const size = Math.min( r * 0.247, point.gap * 0.246 );
            const normal = normalAt( group, point, r + size * hitHeight, distance );
            layout.sites[ step ] = {
                ...path.nodes[ step ],
                step,
                center,
                normal,
                size: size * scale,
                position: normal.map( ( v ) => v * body.radius ),
            };
        }
    }
}
