import { clamp } from './layout.js';
import { formationFrame } from './mapFormation.js';
import { formationLabels, tagPositions } from './formationLabels.js';

const mix = ( a, b, t ) => a + ( b - a ) * t;
const offset = ( a, key ) => a[ key ] - a.world[ key ];

// Labels that choose a fresh slot every frame can jump from one side of
// a moving planet to the other. Find a low-motion sequence of clear slots
// between two fixed layouts. This calculation runs once per transition.
function candidates( layout, frame, start, end, t, wide ) {
    const focus = start.map( ( tag ) => frame.points.find( ( p ) => p.key === tag.world.key ) );
    const [ first, second ] = focus.map( ( world, i ) => {
        const anchor = {};
        for ( const key of [ 'x', 'y' ] )
            anchor[ key ] = world[ key ] + mix( offset( start[ i ], key ), offset( end[ i ], key ), t );
        const rows = tagPositions( layout, frame, focus, i, anchor, wide );
        for ( const tag of rows ) {
            const displacement = Math.hypot( tag.x - anchor.x, tag.y - anchor.y );
            // A passing planet can move behind the tag. The two focus
            // planets and their labels must stay visible.
            const score = tag.cost < 5000 ? tag.cost * 0.012 : tag.cost;
            tag.score = score + displacement / 24;
        }
        rows.sort( ( a, b ) => a.score - b.score );
        if ( !wide ) return rows.slice( 0, 8 );
        const distinct = [];
        for ( const row of rows ) {
            if ( row.score >= 5000 || distinct.length >= 26 ) break;
            if ( distinct.every( ( p ) => Math.abs( p.x - row.x ) > 10 || Math.abs( p.y - row.y ) > 7 ) )
                distinct.push( row );
        }
        return distinct;
    } );
    if ( !second ) return first.map( ( a ) => ( { pair: [ a ], cost: a.score } ) );
    const choices = [];
    for ( const a of first )
        for ( const b of second ) {
            if ( Math.abs( a.x - b.x ) < a.w + 6 && Math.abs( a.y - b.y ) < a.h + 6 ) continue;
            choices.push( { pair: [ a, b ], cost: a.score + b.score } );
        }
    return wide ? choices : choices.sort( ( a, b ) => a.cost - b.cost ).slice( 0, 24 );
}

function crosses( a, b, c, d, w, h ) {
    const x = a.x - c.x,
        y = a.y - c.y;
    const u = b.x - d.x,
        v = b.y - d.y;
    if ( Math.min( x, u ) >= w || Math.max( x, u ) <= -w || Math.min( y, v ) >= h || Math.max( y, v ) <= -h )
        return false;
    // Project the rectangle onto the normal of the relative trajectory.
    return Math.abs( x * v - y * u ) <= w * Math.abs( v - y ) + h * Math.abs( u - x );
}

// Every pair at this time contains the same two planets. Reuse a label's
// clearance and displacement across all positions of the second label.
function travel( previous, next ) {
    let cost = 0;
    for ( let i = 0; i < previous.length; i++ ) {
        const a = previous[ i ],
            b = next[ i ];
        let value = b.steps[ a.slot ];
        if ( value === undefined ) {
            const dx = offset( a, 'x' ) - offset( b, 'x' );
            const dy = offset( a, 'y' ) - offset( b, 'y' );
            value = ( dx * dx + dy * dy ) / 200;
            for ( let j = 0; j < previous.length; j++ ) {
                const c = previous[ j ].world,
                    d = next[ j ].world;
                const r = Math.max( c.r, d.r ) + 6;
                if ( crosses( a, b, c, d, a.w / 2 + r, a.h / 2 + r ) ) value += 2000;
            }
            b.steps[ a.slot ] = value;
        }
        cost += value;
    }
    if ( previous.length > 1 ) {
        const [ a, c ] = previous;
        if ( crosses( a, next[ 0 ], c, next[ 1 ], a.w + 5.5, a.h + 5.5 ) ) cost += 5000;
    }
    return cost;
}

function transition( layout, ids, from, wide = false, interval = 10 ) {
    const start = formationLabels( layout, formationFrame( layout, from ), ids );
    const end = formationLabels( layout, formationFrame( layout, from + 100 ), ids );
    let options = [ { pair: start, total: 0 } ];
    for ( let n = interval; n <= 100; n += interval ) {
        const rows =
            n === 100
                ? [ { pair: end, cost: 0 } ]
                : candidates( layout, formationFrame( layout, from + n ), start, end, n / 100, wide );
        if ( !rows.length ) {
            if ( !wide ) return transition( layout, ids, from, true );
            rows.push( {
                pair: formationLabels( layout, formationFrame( layout, from + n ), ids ),
                cost: 0,
            } );
        }
        for ( const row of rows ) {
            for ( const tag of row.pair ) tag.steps ||= [];
            row.total = Infinity;
            for ( const option of options ) {
                if ( option.total + row.cost >= row.total ) {
                    if ( wide ) break;
                    continue;
                }
                const cost = option.total + row.cost + travel( option.pair, row.pair );
                if ( cost >= row.total ) continue;
                row.total = cost;
                row.prev = option;
            }
        }
        if ( wide ) {
            // Retain a route around either side of the pair, even if
            // the first few steps would be shorter on the other side.
            const cells = new Set();
            options = rows
                .sort( ( a, b ) => a.total - b.total )
                .filter( ( row, index ) => {
                    const key = row.pair
                        .map( ( tag ) => {
                            const x = ( tag.x - tag.world.x ) / tag.w;
                            const y = ( tag.y - tag.world.y ) / tag.h;
                            return Math.round( x * 1.4 ) + ':' + Math.round( y * 0.8 );
                        } )
                        .join( '/' );
                    const first = !cells.has( key );
                    cells.add( key );
                    return first || index < 14;
                } );
        } else options = rows;
    }
    if ( options[ 0 ].total >= 2000 && interval === 10 )
        return transition( layout, ids, from, true, wide ? 5 : 10 );
    const track = [];
    for ( let node = options[ 0 ]; node; node = node.prev ) track.unshift( node.pair );
    return track;
}

export function labelTrack( layout, ids ) {
    const tracks = new Map();
    return ( frame, progress ) => {
        if ( progress % 100 === 0 ) return formationLabels( layout, frame, ids );
        const from = progress < 100 ? 0 : 100;
        if ( !tracks.has( from ) ) tracks.set( from, transition( layout, ids, from ) );
        const track = tracks.get( from );
        const time = ( ( progress - from ) * ( track.length - 1 ) ) / 100;
        const i = Math.floor( time );
        return track[ i ].map( ( a, j ) => {
            const b = track[ i + 1 ][ j ];
            const world = frame.points.find( ( p ) => p.key === a.world.key );
            // Map scale can switch from a height constraint to a width
            // constraint between two keyframes. Follow the actual paper.
            const at = ( key ) => world[ key ] + mix( offset( a, key ), offset( b, key ), time - i );
            const x = clamp( at( 'x' ), a.w / 2 + 5, layout.width - a.w / 2 - 5 );
            const y = clamp( at( 'y' ), a.h / 2 + 5, layout.height - a.h / 2 - 5 );
            return { world, w: a.w, h: a.h, x, y };
        } );
    };
}
