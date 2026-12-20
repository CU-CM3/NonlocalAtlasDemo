import { clamp } from './layout.js';
import { flightPoint } from './flightProjection.js';

// Place the two paper cards on opposite sides of the current track.
// Keep a short ID when a name would cover the planet or leave the view.
function label( layout, point, end ) {
    const { width, height } = layout;
    const { x, y, r, ring } = point;
    const gap = Math.max( 26, r * ( ring ? 1.53 : 1.08 ) + 13 );
    const space = ( end ? y : height - y ) - gap;
    const full = width >= 360 && space > 66;
    const name = width >= 290 && space > 44;
    const w = full
        ? Math.min( 248, Math.floor( width * 0.48 ) )
        : name
          ? Math.min( 192, Math.floor( width * 0.47 ) )
          : 57;
    const h = full ? 58 : name ? 39 : 24;
    const size = Math.max( 32, 2 * r + 10 );
    if ( ( end ? y : height - y ) < size / 2 + 30 ) {
        // A short window can leave too little room even for two letters.
        // Slide the code around the rim, clear of the link in the middle.
        const dy = end ? 13 - y : height - 13 - y;
        const reach = size / 2 + 3;
        const rise = Math.max( 0, Math.abs( dy ) - 11 );
        const dx = 23 + Math.sqrt( Math.max( 0, reach ** 2 - rise ** 2 ) );
        const side = x < 25 + dx ? 1 : x > width - 25 - dx ? -1 : x < width / 2 ? -1 : 1;
        return { ...point, size, w: 46, h: 22, dx: side * dx, dy };
    }
    const cx = clamp( x, w / 2 + 4, width - w / 2 - 4 );
    const cy = clamp( y + ( end ? -1 : 1 ) * ( gap + h / 2 ), h / 2 + 4, height - h / 2 - 4 );
    return {
        ...point,
        full,
        name,
        w,
        h,
        dx: cx - x,
        dy: cy - y,
        size,
    };
}

// Move each end around the rim in the direction of the tangent. This
// makes space for neighboring planets beside a cluster of parallel links.
// Equal shifts at both ends preserve the midpoint and arrow direction.
function rimOffset( chord, bend ) {
    const slope = ( 4 * bend ) / chord.span;
    return ( chord.rim * slope ) / Math.sqrt( 1 + slope * slope );
}

// Find a gentle common bend for all the strokes. Work in the projected
// chord frame so a large background world cannot look like a third stop.
function bendFor( layout, pose, labels, chord, offsets ) {
    const { p, dx, dy, span } = chord;
    const [ a, b ] = labels;
    const field = [];
    for ( const body of layout.bodies ) {
        if ( body.planet === a.planet || body.planet === b.planet ) continue;
        const item = flightPoint( layout, pose, body );
        if ( !item ) continue;
        const x = item.x - p.x,
            y = item.y - p.y;
        const along = dx * x + dy * y;
        const side = dx * y - dy * x;
        const r = item.r * ( item.ring ? 1.61 : 1.09 );
        if ( along < -r - 4 || along > span + r + 4 ) continue;
        field.push( { along, side, r } );
    }
    const limit = Math.min( span * 0.4, layout.width * 0.27, layout.height * 0.27 );
    let bend = 0,
        best = Infinity;
    for ( let i = 0; i <= 24; i++ ) {
        const angle = Math.ceil( i / 2 ) * ( i % 2 ? 1 : -1 );
        const turn = ( limit * angle ) / 12;
        let cost = Math.abs( angle );
        for ( const lane of offsets ) {
            const d = lane + turn;
            const x = p.x + ( dx * span ) / 2 - dy * d;
            const y = p.y + ( dy * span ) / 2 + dx * d;
            const edge = Math.min( x, layout.width - x, y, layout.height - y );
            if ( edge < 20 ) {
                cost = Infinity;
                break;
            }
            // A title is also a button. It must not cover the source button,
            // even when the other worlds leave no clear route for a stroke.
            for ( const card of labels ) {
                const u = Math.max( 0, Math.abs( x - card.x - card.dx ) - card.w / 2 );
                const v = Math.max( 0, Math.abs( y - card.y - card.dy ) - card.h / 2 );
                cost += 1e5 * Math.max( 0, 18 - Math.sqrt( u * u + v * v ) );
            }
            const offset = rimOffset( chord, d );
            const height = d - offset;
            const slope = ( 4 * height ) / span;
            for ( const obstacle of field ) {
                const { along, side, r } = obstacle;
                // Project the center onto the tangent twice. Clip to the
                // finite arc at both ends, especially for a short chord.
                let t = clamp( along / span, 0, 1 );
                for ( let n = 0; n < 2; n++ ) {
                    const rise = slope * ( 1 - 2 * t );
                    const error = offset + 4 * t * ( 1 - t ) * height - side;
                    t = clamp(
                        t + ( along - span * t - error * rise ) / ( span * ( 1 + rise * rise ) ),
                        0,
                        1,
                    );
                }
                const error = offset + 4 * t * ( 1 - t ) * height - side;
                const gap = Math.sqrt( ( t * span - along ) ** 2 + error * error ) - r;
                const tip = Math.sqrt( ( along - span / 2 ) ** 2 + ( d - side ) ** 2 ) - 15 - r;
                cost +=
                    14 * Math.max( 0, 4 - gap ) +
                    650 * Math.max( 0, 1.3 - gap ) +
                    650 * Math.max( 0, 1.8 - tip );
            }
        }
        if ( cost < best ) {
            bend = turn;
            best = cost;
        }
        if ( best <= Math.abs( angle ) ) break;
    }
    return { bend, cost: best };
}

// A shortest step can have several independent records. Keep every stroke
// and its own direction, even if two papers also share an undirected link.
function tracks( layout, pose, links, labels ) {
    const [ a, b ] = labels;
    const length = Math.hypot( b.x - a.x, b.y - a.y );
    const dx = ( b.x - a.x ) / length,
        dy = ( b.y - a.y ) / length;
    const radius = ( p ) => Math.max( 20, p.r * ( p.ring ? 1.58 : 1.1 ) + 9 );
    const tight = length - radius( a ) - radius( b ) < 34;
    const begin = tight ? Math.max( 19, a.r + 7 ) : radius( a );
    const finish = tight ? Math.max( 19, b.r + 7 ) : radius( b );
    const p = { x: a.x + begin * dx, y: a.y + begin * dy };
    const q = { x: b.x - finish * dx, y: b.y - finish * dy };
    const span = length - begin - finish;
    const spacing = clamp( span * 0.11, 33, 54 );
    const offsets = links.map( ( _, index ) => ( index - ( links.length - 1 ) / 2 ) * spacing );
    const chord = { p, dx, dy, span, rim: Math.min( begin, finish, span / 4 ) };
    const { bend, cost } = bendFor( layout, pose, labels, chord, offsets );
    const lanes = links.map( ( link, index ) => {
        const shift = offsets[ index ] + bend;
        const x = ( p.x + q.x ) / 2 - dy * shift;
        const y = ( p.y + q.y ) / 2 + dx * shift;
        const offset = rimOffset( chord, shift );
        const cx = x - dy * ( shift - offset ),
            cy = y + dx * ( shift - offset );
        const end = ( point ) => [ point.x - dy * offset, point.y + dx * offset ].join( ',' );
        return {
            x,
            y,
            link,
            angle: ( Math.atan2( dy, dx ) * 180 ) / Math.PI,
            marker: span > 17,
            path: 'M' + end( p ) + ' Q' + cx + ',' + cy + ' ' + end( q ),
        };
    } );
    return { cost, lanes };
}

export function flightTargets( layout, course, leg, pose, progress ) {
    const { from, to } = course;
    const start = flightPoint( layout, pose, from );
    if ( pose.turn !== undefined ) return { labels: [ label( layout, start, false ) ], lanes: [] };
    const end = flightPoint( layout, pose, to );
    const ready = progress === 0;
    const labels = ready
        ? [ label( layout, start, false ), label( layout, end, true ) ]
        : [ label( layout, end, false ) ];
    if ( !ready ) return { labels, lanes: [] };
    return { labels, ...tracks( layout, pose, leg.links, labels ) };
}
