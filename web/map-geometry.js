import { groupConnections, pairKey, relationTypes } from './paper-relations.js';

function boxCenter( { x, y, w, h } ) {
    return { x: x + w / 2, y: y + h / 2 };
}

function paddedBox( { x, y, w, h }, padding ) {
    return { x: x - padding, y: y - padding, w: w + 2 * padding, h: h + 2 * padding };
}

function inside( point, box ) {
    return point.x > box.x && point.x < box.x + box.w && point.y > box.y && point.y < box.y + box.h;
}

function boundary( box, target ) {
    const center = boxCenter( box );
    const dx = target.x - center.x;
    const dy = target.y - center.y;
    const scale = Math.min( box.w / 2 / Math.abs( dx || 1e-12 ), box.h / 2 / Math.abs( dy || 1e-12 ) );
    return { x: center.x + scale * dx, y: center.y + scale * dy };
}

// Clip a segment to the open interior. Touching a corner or following a card edge is allowed.
export function crossesBox( start, end, box ) {
    const left = box.x + 0.01;
    const right = box.x + box.w - 0.01;
    const top = box.y + 0.01;
    const bottom = box.y + box.h - 0.01;
    let enter = 0;
    let leave = 1;
    const dx = end.x - start.x;
    if ( Math.abs( dx ) < 1e-9 ) {
        if ( start.x <= left || start.x >= right ) return false;
    } else {
        const first = ( left - start.x ) / dx;
        const last = ( right - start.x ) / dx;
        enter = Math.max( enter, Math.min( first, last ) );
        leave = Math.min( leave, Math.max( first, last ) );
        if ( enter >= leave ) return false;
    }

    const dy = end.y - start.y;
    if ( Math.abs( dy ) < 1e-9 ) {
        if ( start.y <= top || start.y >= bottom ) return false;
    } else {
        const first = ( top - start.y ) / dy;
        const last = ( bottom - start.y ) / dy;
        enter = Math.max( enter, Math.min( first, last ) );
        leave = Math.min( leave, Math.max( first, last ) );
    }
    return enter < leave;
}

function cornersOf( box, padding ) {
    const left = box.x - padding;
    const top = box.y - padding;
    const right = box.x + box.w + padding;
    const bottom = box.y + box.h + padding;
    return [
        { x: left, y: top },
        { x: right, y: top },
        { x: right, y: bottom },
        { x: left, y: bottom },
    ];
}

// The visibility graph contains the two endpoints and the unobstructed box corners.
// Dijkstra's algorithm gives the shortest polyline around the expanded cards.
function shortestRoute( vertices, blocked ) {
    const distances = Array( vertices.length ).fill( Infinity );
    const previous = [];
    const visited = new Set();
    distances[ 0 ] = 0;
    while ( visited.size < vertices.length ) {
        let current = -1;
        for ( let index = 0; index < vertices.length; index++ ) {
            if ( !visited.has( index ) && ( current < 0 || distances[ index ] < distances[ current ] ) )
                current = index;
        }
        if ( current < 0 || !Number.isFinite( distances[ current ] ) || current === 1 ) break;
        visited.add( current );
        const start = vertices[ current ];
        for ( let next = 0; next < vertices.length; next++ ) {
            if ( visited.has( next ) ) continue;
            const end = vertices[ next ];
            if ( blocked( start, end, current === 0 || next === 0, current === 1 || next === 1 ) )
                continue;
            const distance = distances[ current ] + Math.hypot( start.x - end.x, start.y - end.y );
            if ( distance < distances[ next ] ) {
                distances[ next ] = distance;
                previous[ next ] = current;
            }
        }
    }
    if ( !Number.isFinite( distances[ 1 ] ) ) return vertices.slice( 0, 2 );
    const path = [];
    for ( let index = 1; index !== undefined; index = previous[ index ] ) path.unshift( vertices[ index ] );
    return path;
}

export function connectionRoute( source, target, obstacles = [], clearance = 0 ) {
    const start = boxCenter( source );
    const end = boxCenter( target );
    let path = [ start, end ];
    if ( obstacles.some( ( box ) => crossesBox( start, end, box ) ) ) {
        const sourceBox = paddedBox( source, clearance );
        const targetBox = paddedBox( target, clearance );
        const boxes = [ ...obstacles, sourceBox, targetBox ];
        const padding = clearance > 0 ? 0.1 : 14;
        const corners = boxes
            .flatMap( ( box ) => cornersOf( box, padding ) )
            .filter( ( point ) => !boxes.some( ( box ) => inside( point, box ) ) );
        const blocked = ( first, last, allowSource, allowTarget ) =>
            obstacles.some( ( box ) => crossesBox( first, last, box ) ) ||
            ( !allowSource && crossesBox( first, last, sourceBox ) ) ||
            ( !allowTarget && crossesBox( first, last, targetBox ) );
        path = shortestRoute( [ start, end, ...corners ], blocked );
    }
    path[ 0 ] = boundary( source, path[ 1 ] );
    path[ path.length - 1 ] = boundary( target, path.at( -2 ) );
    return path;
}

export function parallelRoute( path, a, b, offset ) {
    const vectors = path.slice( 1 ).map( ( p, i ) => {
        const dx = p.x - path[ i ].x;
        const dy = p.y - path[ i ].y;
        const len = Math.hypot( dx, dy ) || 1;
        return { x: dx / len, y: dy / len };
    } );
    const displaced = ( p, v ) => ( { x: p.x - v.y * offset, y: p.y + v.x * offset } );
    const shifted = [ displaced( path[ 0 ], vectors[ 0 ] ) ];
    for ( let i = 1; i < path.length - 1; i++ ) {
        const u = vectors[ i - 1 ];
        const v = vectors[ i ];
        const p = displaced( path[ i ], u );
        const q = displaced( path[ i ], v );
        const cross = u.x * v.y - u.y * v.x;
        if ( Math.abs( cross ) < 1e-8 ) {
            shifted.push( q );
            continue;
        }
        const t = ( ( q.x - p.x ) * v.y - ( q.y - p.y ) * v.x ) / cross;
        const joint = { x: p.x + t * u.x, y: p.y + t * u.y };
        if (
            Math.hypot( joint.x - path[ i ].x, joint.y - path[ i ].y ) >
            Math.max( 36, Math.abs( offset ) * 4 )
        )
            shifted.push( p, q );
        else shifted.push( joint );
    }
    shifted.push( displaced( path.at( -1 ), vectors.at( -1 ) ) );
    // Intersect the offset segment with the card, rather than clamping coordinates.
    for ( const [ i, box, v, exit ] of [
        [ 0, a, vectors[ 0 ], true ],
        [ shifted.length - 1, b, vectors.at( -1 ), false ],
    ] ) {
        const p = shifted[ i ];
        const hits = [];
        for ( const x of [ box.x, box.x + box.w ] )
            if ( Math.abs( v.x ) > 1e-8 ) {
                const t = ( x - p.x ) / v.x;
                const y = p.y + t * v.y;
                if ( y >= box.y - 1e-7 && y <= box.y + box.h + 1e-7 ) hits.push( { x, y, t } );
            }
        for ( const y of [ box.y, box.y + box.h ] )
            if ( Math.abs( v.y ) > 1e-8 ) {
                const t = ( y - p.y ) / v.y;
                const x = p.x + t * v.x;
                if ( x >= box.x - 1e-7 && x <= box.x + box.w + 1e-7 ) hits.push( { x, y, t } );
            }
        if ( hits.length ) {
            hits.sort( ( p, q ) => p.t - q.t );
            const hit = exit ? hits.at( -1 ) : hits[ 0 ];
            shifted[ i ] = { x: hit.x, y: hit.y };
        }
    }
    return shifted;
}

const pathData = ( points ) => points.map( ( p, i ) => ( i ? 'L' : 'M' ) + p.x + ',' + p.y ).join( ' ' );

// The complete pair determines lanes; filters and focus never enter geometry.
export function connectionGeometry(
    connections,
    positions,
    zoom,
    fixedObstacles = [],
    laneZoom = zoom,
) {
    const groups = groupConnections( connections );
    const result = new Map();
    const types = Object.keys( relationTypes );
    const arrowZoom = Math.max( 0.2, zoom );
    for ( const group of groups.values() ) {
        group.sort(
            ( a, b ) => types.indexOf( a.type ) - types.indexOf( b.type ) || a.id.localeCompare( b.id ),
        );
        const [ from, to ] = pairKey( group[ 0 ] ).split( '|' );
        const a = positions.get( from );
        const b = positions.get( to );
        // Keep a small screen-space gap from boxes and text at every map scale.
        const obstacles = [ ...positions ]
            .filter( ( [ id ] ) => id !== from && id !== to )
            .map( ( [ , box ] ) => box )
            .concat( fixedObstacles )
            .map( ( box ) => paddedBox( box, 4 / zoom ) );
        const arrowObstacles = [ a, b, ...obstacles ];
        let spacing = 14 / Math.max( 0.2, laneZoom );
        let route;
        // Reduce the lane spacing when padded obstacles close a passage around a card.
        for ( ; ; spacing /= 2 ) {
            const padding = ( ( group.length - 1 ) * spacing ) / 2 + 8;
            const expanded = obstacles.map( ( box ) => paddedBox( box, padding ) );
            route = connectionRoute( a, b, expanded, padding );
            if (
                group.length === 1 ||
                spacing < 1 ||
                route.length > 2 ||
                !expanded.some( ( box ) => crossesBox( route[ 0 ], route[ 1 ], box ) )
            )
                break;
        }
        group.forEach( ( r, i ) => {
            let points = parallelRoute( route, a, b, ( i - ( group.length - 1 ) / 2 ) * spacing );
            if ( r.from !== from ) points = points.reverse();
            const arrow = relationTypes[ r.type ].directed
                ? directionArrow( points, arrowZoom, arrowObstacles )
                : [];
            result.set( r.id, { points, d: pathData( points ), arrow, arrowD: pathData( arrow ) } );
        } );
    }
    return result;
}

export function directionArrow( points, zoom, boxes = [] ) {
    const blocked = boxes.map( ( box ) => paddedBox( box, 1 / zoom ) );
    for ( const [ lengthPx, halfPx ] of [
        [ 9, 4.5 ],
        [ 7, 4 ],
        [ 5, 3 ],
        [ 3, 2 ],
    ] )
        for ( let i = points.length - 1; i > 0; i-- ) {
            const p = points[ i ];
            const q = points[ i - 1 ];
            const dx = p.x - q.x;
            const dy = p.y - q.y;
            const len = Math.hypot( dx, dy );
            const length = lengthPx / zoom;
            const half = halfPx / zoom;
            if ( len < length + 2 / zoom ) continue;
            const ux = dx / len;
            const uy = dy / len;
            for ( const d of [ 15 / zoom, len * 0.25, len * 0.5, len * 0.75, 3 / zoom, 1.5 / zoom ] ) {
                if ( d < 1 / zoom || d + length > len ) continue;
                const tip = { x: p.x - ux * d, y: p.y - uy * d };
                const tail = { x: tip.x - ux * length, y: tip.y - uy * length };
                const arrow = [
                    { x: tail.x - uy * half, y: tail.y + ux * half },
                    tip,
                    { x: tail.x + uy * half, y: tail.y - ux * half },
                ];
                if (
                    blocked.some(
                        ( b ) =>
                            arrow.some( ( point ) => inside( point, b ) ) ||
                            crossesBox( arrow[ 0 ], arrow[ 1 ], b ) ||
                            crossesBox( arrow[ 1 ], arrow[ 2 ], b ),
                    )
                )
                    continue;
                return arrow;
            }
        }
    return [];
}
