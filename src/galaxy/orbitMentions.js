import { project } from './layout.js';
import { projectedArc } from './mentionArc.js';
import { geography } from './geography.js';

// The chart and the list cover the whole planet. On the globe show only
// explicit text mentions, and only when both buildings and the direction
// of the arrow are easy to distinguish from this angle.
export function orbitRoof( pin, layout, pose ) {
    const { site, position, size, normal, r } = pin;
    const tower = site.building.shape === 'tower';
    const height = tower ? 2.1 : site.section === 'numerical' ? 1.42 : 1.12;
    const top = position.map( ( x, i ) => x + height * normal[ i ] * size );
    return [
        { x: pin.x, y: pin.y, r: Math.max( 12, r * 1.06 ) },
        { ...project( position, layout, pose ), r: r * 1.04 },
        { ...project( top, layout, pose ), r: r * ( tower ? 0.65 : 0.79 ) },
    ];
}

export function clearOrbitPoint( point, radius, disks, boxes ) {
    for ( const d of disks ) {
        const x = d.x - point.x;
        const y = d.y - point.y;
        if ( x * x + y * y < ( radius + d.r ) ** 2 ) return false;
    }
    for ( const b of boxes ) {
        const x = Math.max( 0, Math.abs( b.x - point.x ) - b.w / 2 );
        const y = Math.max( 0, Math.abs( b.y - point.y ) - b.h / 2 );
        if ( x * x + y * y < radius * radius ) return false;
    }
    return true;
}

// At grazing angles one roof can project past its neighbor. End each
// visible segment closer to its own pin than to any other building.
function nearest( point, own, plots ) {
    const d = ( point.x - own.x ) ** 2 + ( point.y - own.y ) ** 2;
    return plots.every( ( p ) => p === own || ( point.x - p.x ) ** 2 + ( point.y - p.y ) ** 2 > d );
}

// Trim at the outlines of the buildings. A path that turns back on
// itself, passes behind the planet, or crosses a label is ambiguous.
function fit( points, a, b, occupied ) {
    const { disks, boxes, width, height } = occupied;
    const dx = b.x - a.x,
        dy = b.y - a.y;
    const start = points.findIndex( ( p ) => clearOrbitPoint( p, 4, a.roof, [] ) );
    const end = points.findLastIndex( ( p ) => clearOrbitPoint( p, 4, b.roof, [] ) );
    if ( start < 1 || end - start < 4 ) return;
    const first = points[ start ],
        last = points[ end ];
    if ( !nearest( first, a, occupied.plots ) || !nearest( last, b, occupied.plots ) ) return;
    const length = Math.hypot( last.x - first.x, last.y - first.y );
    if ( length < 21 ) return;
    const center = ( end + start ) / 2 + 0.5;
    let best = Infinity,
        clear = false,
        index;
    for ( let i = start; i <= end; i++ ) {
        const p = points[ i ],
            prior = points[ i - 1 ];
        const vx = p.x - prior.x,
            vy = p.y - prior.y;
        if ( vx * dx + vy * dy <= 0 || p.z < 0 ) return;
        if ( !clearOrbitPoint( p, 3, disks, boxes ) ) return;
        // At high zoom a label corner can fit between two path samples.
        if ( i > start ) {
            const n = Math.ceil( Math.hypot( vx, vy ) / 2.5 );
            for ( let j = 1; j < n; j++ ) {
                const sample = { x: prior.x + ( vx * j ) / n, y: prior.y + ( vy * j ) / n };
                if ( !clearOrbitPoint( sample, 3, disks, boxes ) ) return;
            }
        }
        const gap = Math.abs( i - center );
        if ( i === start || i === end || gap > ( end - start ) * 0.27 ) continue;
        if ( Math.min( p.x, p.y, width - p.x, height - p.y ) < 15 ) continue;
        if ( !clearOrbitPoint( p, 13, disks, boxes ) ) continue;
        // The arrow is round. Some touch screens also include the corners
        // of its button. Prefer a path that clears the full rectangle.
        const room = occupied.plots.every(
            ( q ) =>
                Math.max( Math.abs( p.x - q.x ), Math.abs( p.y - q.y ) ) >=
                12.75 + Math.max( 12, q.r * 1.005 ),
        );
        if ( ( clear && !room ) || ( clear === room && gap >= best ) ) continue;
        best = gap;
        clear = room;
        index = i;
    }
    if ( index == null ) return;
    const before = points[ index - 1 ],
        after = points[ index + 1 ];
    const angle = Math.atan2( after.y - before.y, after.x - before.x );
    const marker = points[ index ];
    const size = Math.max( 15, Math.min( 25, length * 0.62 ) );
    return { first, last, marker, size, angle, clear, points: points.slice( start, end + 1 ) };
}

function candidates( pins, mentions, selected ) {
    const visible = new Map(
        pins.filter( ( p ) => p.cosine > 0.12 && p.included !== false ).map( ( p ) => [ p.site, p ] ),
    );
    const rows = [];
    for ( const mention of mentions ) {
        const a = visible.get( mention.from ),
            b = visible.get( mention.to );
        if ( !a || !b || ( selected && selected !== a.key && selected !== b.key ) ) continue;
        const span = Math.hypot( a.x - b.x, a.y - b.y );
        const space = span - Math.max( 12, a.r ) - Math.max( 12, b.r );
        if ( space < 12 ) continue;
        const cross = a.site.section !== b.site.section;
        rows.push( { a, b, mention, rank: Number( cross ) * 4 + a.cosine + b.cosine } );
    }
    return rows.sort( ( a, b ) => b.rank - a.rank );
}

export function orbitMentions( layout, pose, pins, tags, compass, mentions, selected ) {
    if ( !mentions?.length ) return [];
    const plots = pins.map( ( p ) => ( { ...p, roof: orbitRoof( p, layout, pose ) } ) );
    const { width, height } = layout;
    const boxes = Object.values( tags );
    if ( compass ) boxes.push( compass );
    const disks = plots.flatMap( ( p ) => p.roof );
    const paths = [];
    const limit = Math.min( width, height ) < 340 ? 3 : 5;
    for ( const { a, b, mention } of candidates( plots, mentions, selected ) ) {
        // Choose the preferred side on the original globe. For two
        // mentions of the same building, this leaves more of its roof free.
        const side = a.normal[ 1 ] * b.normal[ 0 ] - a.normal[ 0 ] * b.normal[ 1 ] >= 0 ? 1 : -1;
        let route;
        for ( const turn of [ 0.16, -0.16, 0.29, -0.29, 0, 0.42, -0.42 ] ) {
            const bend = side * turn;
            const points = projectedArc( layout, pose, a, b, bend );
            const candidate = fit( points, a, b, { boxes, disks, width, height, plots } );
            if ( !candidate ) continue;
            if ( !route || candidate.clear ) route = { ...candidate, bend };
            if ( route.clear ) break;
        }
        if ( !route ) continue;
        const path = 'M' + route.points.map( ( p ) => p.x.toFixed( 1 ) + ',' + p.y.toFixed( 1 ) ).join( 'L' );
        const pair = geography( a.planet ).pairs.find( ( row ) => row.direct.includes( mention ) );
        paths.push( {
            ...route,
            path,
            key: 'm-' + mention.id,
            mention,
            distance: pair.angle,
        } );
        disks.push( { ...route.marker, r: 13 } );
        for ( const p of route.points ) disks.push( { x: p.x, y: p.y, r: 3 } );
        if ( paths.length === limit ) break;
    }
    return paths;
}
