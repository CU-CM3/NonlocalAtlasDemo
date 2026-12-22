import { detour } from './districtDetour.js';

// A mention names two records. Keep its arrow away from both codes and
// from the other buildings, which remain selectable in the background.
function distance( p, q ) {
    return Math.sqrt( ( p.x - q.x ) ** 2 + ( p.y - q.y ) ** 2 );
}

function labelGap( p, { x, y, w, h } ) {
    const dx = Math.abs( p.x - x ) - w / 2;
    const dy = Math.abs( p.y - y ) - h / 2;
    return Math.max( dx, dy );
}

function clearanceAt( p, { width, height, labels, others, a, b } ) {
    const ends = Math.min( distance( a, p ) - a.hit, distance( b, p ) - b.hit );
    if ( ends < 1 ) return;
    let codes = Math.min( p.x, width - p.x, p.y, height - p.y );
    for ( const tag of labels ) codes = Math.min( codes, labelGap( p, tag ) );
    let gap = codes;
    for ( const other of others ) gap = Math.min( gap, distance( p, other ) - other.hit );
    return { gap, codes, space: Math.min( gap, ends ) };
}

function pointsForward( u, v, { a, b, length } ) {
    const dot = ( v.x - u.x ) * ( b.x - a.x ) + ( v.y - u.y ) * ( b.y - a.y );
    return dot > 0.12 * length * distance( u, v );
}

function candidate( field, bow, skew, alternate ) {
    const { a, b, length } = field;
    const dx = b.x - a.x,
        dy = b.y - a.y;
    const left = dy / length,
        up = -dx / length;
    const n = alternate
        ? alternate.length
        : Math.min( 168, Math.max( 42, Math.ceil( ( length + 2 * Math.abs( bow ) ) / 5 ) ) );
    const points = [];
    let travel = 0,
        reverse = 0,
        previous = a;
    let clearance = 10,
        codeGap = 6,
        index = 0,
        room = -Infinity,
        best = -Infinity;
    for ( let i = 1; i < n; i++ ) {
        const t = i / n;
        const offset = 4 * t * ( 1 - t ) * bow * ( 1 + ( t - 0.5 ) * skew );
        const p = alternate
            ? alternate[ i - 1 ]
            : { x: a.x + dx * t + left * offset, y: a.y + dy * t + up * offset };
        const { x, y } = p;
        if ( alternate ) {
            travel += distance( p, previous );
            reverse += Math.max( 0, ( previous.x - x ) * dx + ( previous.y - y ) * dy );
            previous = p;
        }
        const local = clearanceAt( p, field );
        if ( !local ) continue;
        const { codes, gap, space } = local;
        points.push( p );
        codeGap = Math.min( codeGap, codes );
        clearance = Math.min( clearance, gap );
        let rank = Math.min( 16, space ) - Math.abs( 0.5 - t ) * Math.min( 5, Math.max( 1, space - 11 ) );
        if ( alternate && !pointsForward( alternate[ i - 2 ] || a, alternate[ i ], field ) ) rank -= 12;
        if ( rank > best ) {
            best = rank;
            index = points.length - 1;
            room = space;
        }
    }
    if ( points.length < 3 ) return;
    // A short path and a gentle bend win once the text, tip and buildings fit.
    const fit = ( value, limit ) => Math.min( 0, value - limit );
    // A wide passage can require a long loop around a whole row. Try a
    // narrower passage before accepting a route that doubles back.
    const penalty = alternate
        ? 9 * Math.max( 0, ( travel + distance( previous, b ) ) / length - 1.25 ) +
          ( 24 * reverse ) / ( length * length )
        : Math.abs( Math.abs( bow ) - 0.15 * length ) / length + 0.26 * Math.abs( skew );
    const score =
        80 * fit( room, 6.5 ) +
        44 * fit( codeGap, 2.8 ) +
        35 * fit( clearance, 1.35 ) +
        7 * fit( room, 10 ) +
        2 * fit( room, 12.5 ) +
        8 * fit( codeGap, 3.15 ) +
        1.2 * fit( clearance, 4 ) -
        penalty;
    return { points, score, index, room, codeGap, clearance, penalty };
}

// On a compact phone the widest space can lie just off the centerline.
// Keep the line inside the opaque badge and its arrow parallel to the street.
function placeBadge( field, { index, room, points } ) {
    let marker = points[ index ];
    let best = room;
    if ( room >= 12.5 ) return { marker, room, index };
    for ( let i = 1; i < points.length - 1; i++ ) {
        if ( !pointsForward( points[ i - 1 ], points[ i + 1 ], field ) ) continue;
        const p = points[ i ];
        const shift = Math.abs( i / ( points.length - 1 ) - 0.5 );
        for ( const radius of [ 1.6, 3.2, 4.2 ] ) {
            for ( let j = 0; j < 12; j++ ) {
                const angle = ( j * Math.PI ) / 6;
                const q = { x: p.x + Math.cos( angle ) * radius, y: p.y + Math.sin( angle ) * radius };
                const gap = clearanceAt( q, field )?.space;
                if ( !gap || radius > 0.49 * gap ) continue;
                const score = Math.min( 12.75, gap ) - 0.16 * radius - shift;
                if ( score <= best ) continue;
                best = score;
                marker = q;
                room = gap;
                index = i;
            }
        }
    }
    return { marker, room, index };
}

export function districtArc( layout, pins, pair, tags ) {
    const selected = ( pin ) => pin.site === pair.from || pin.site === pair.to;
    const ends = pins.filter( selected );
    if ( ends.length !== 2 ) return;
    const body = ( p ) => ( { x: p.x, y: p.y, hit: Math.max( 12, 1.05 * p.r ) } );
    const a = body( ends.find( ( p ) => p.site === pair.from ) );
    const b = body( ends.find( ( p ) => p.site === pair.to ) );
    const length = distance( a, b );
    if ( length < 16 ) return;
    const field = {
        a,
        b,
        length,
        width: layout.width,
        height: layout.height,
        labels: ends.map( ( p ) => tags[ p.key ] ).filter( Boolean ),
        others: pins.filter( ( p ) => !selected( p ) ).map( body ),
    };
    let route;
    for ( const skew of [ 0, 1.3, -1.3 ] ) {
        for ( const bend of [
            0.15, -0.15, 0.32, -0.32, 0, 0.49, -0.49, 0.68, -0.68, 0.82, -0.82, 0.87, -0.87, 0.58,
            -0.58,
        ] ) {
            const option = candidate( field, bend * length, skew );
            if ( option && ( !route || option.score > route.score ) ) route = option;
            if ( route?.score === 0 ) break;
        }
        if ( route && route.score >= -0.33 ) break;
    }
    for ( const margin of [ 6, 3.5, 1.7 ] ) {
        if (
            route &&
            route.clearance > 2.6 &&
            route.codeGap > 3.1 &&
            route.room >= 12.1 &&
            route.penalty < 1.4
        )
            break;
        const path = detour( field, margin );
        if ( !path ) continue;
        const option = candidate( field, 0, 0, path );
        if ( option && ( !route || option.score > route.score ) ) route = option;
    }
    // At a shallow manual angle one roof can hide the route to the next.
    // Never place the passage button behind a building or over its code.
    if ( !route || route.room < 6.5 || route.codeGap < 1 || route.clearance < 0 ) return;
    const { points } = route;
    const { marker, index, room } = placeBadge( field, route );
    const before = points[ index - 1 ] || a,
        after = points[ index + 1 ] || b;
    const angle = Math.atan2( after.y - before.y, after.x - before.x );
    const factor = Math.min( 1, Math.max( 0.64, ( room - 0.65 ) / 11 ) );
    return {
        ...route,
        index,
        room,
        start: points[ 0 ],
        marker,
        path: 'M' + points.map( ( p ) => p.x.toFixed( 1 ) + ',' + p.y.toFixed( 1 ) ).join( 'L' ),
        arrow: `translate(${marker.x} ${marker.y}) rotate(${( angle * 180 ) / Math.PI}) scale(${factor})`,
    };
}
