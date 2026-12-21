import { fits } from './annotations.js';
import { crossesLane } from './mapLanes.js';

// A short line connects an ID to the surface it opens. Keep the system names
// and route counts in their usual positions when the reader adds labels.
export function paperLabels( layout, bodies, names, badges, selection, measure ) {
    const reserved = [ ...names.labels, ...badges.map( ( line ) => line.badge ) ];
    const include = selection?.origin
        ? ( body ) => body.planet === selection.origin || selection.peers.has( body.planet.id )
        : undefined;
    if ( selection?.other && layout.width >= 600 && layout.height >= 410 ) {
        const ends = [ selection.origin, selection.other ];
        const width = Math.ceil( Math.max( ...ends.map( ( paper ) => measure( paper.name, 14 ) ) ) ) + 22;
        const titles = positionLabels( layout, bodies, reserved, { include, width } );
        if ( titles.length === 2 ) return titles;
    }
    return positionLabels( layout, bodies, reserved, { include } );
}

// Place temporary IDs last. Keep them clear of the measured card and the
// arrowheads, without moving any of the map's interactive targets.
export function previewLabels( layout, obstacles, card, key, peers, routes ) {
    const bodies = [];
    const reserved = [ card ];
    for ( const item of obstacles ) {
        if ( item.planet || item.system ) bodies.push( item );
        else reserved.push( item );
    }
    return positionLabels( layout, bodies, reserved, {
        include: ( p ) => p.key === key || peers.has( p.planet.id ),
        routes,
    } );
}

function positionLabels( layout, bodies, reserved, { include, routes, width: titleWidth } ) {
    const { width, height } = layout;
    const stars = new Map( bodies.filter( ( p ) => p.system ).map( ( p ) => [ p.system.name, p ] ) );
    const planets = bodies.filter(
        ( p ) =>
            p.planet &&
            ( !include || include( p ) ) &&
            p.x >= 0 &&
            p.x <= width &&
            p.y >= 0 &&
            p.y <= height,
    );
    const occupied = [
        ...bodies.map( ( p ) => ( { x: p.x, y: p.y, r: p.system ? p.hit + 1 : p.r + 3 } ) ),
        ...reserved,
    ];
    const compact = Math.min( width, height ) < 500;
    const font = titleWidth ? 14 : compact ? 11 : 12;
    const w =
        titleWidth ||
        Math.max(
            25,
            Math.ceil( Math.max( ...planets.map( ( p ) => p.planet.id.length ) ) * font * 0.61 + 4 ),
        );
    const h = titleWidth ? 50 : 24;
    const fixedCount = occupied.length;
    let labels = [];
    for ( const body of planets ) {
        const star =
            ( titleWidth && planets.find( ( p ) => p !== body ) ) || stars.get( body.planet.system );
        const radial = Math.atan2( body.y - star.y, body.x - star.x );
        let best;
        let lowest = Infinity;
        for ( const offset of [ 5, 16, 29, 45, 64, 84, 105, 128, 156 ] ) {
            if ( lowest < offset ) break;
            const sectors = offset <= 16 ? 16 : offset <= 45 ? 24 : 48;
            for ( let i = 0; i < sectors; i++ ) {
                const angle = radial + ( i * 2 * Math.PI ) / sectors;
                const dx = Math.cos( angle ),
                    dy = Math.sin( angle );
                const start = body.r + 2;
                const half = Math.min( w / ( 2 * Math.abs( dx ) ), h / ( 2 * Math.abs( dy ) ) );
                const distance = body.r + offset + ( w * Math.abs( dx ) + h * Math.abs( dy ) ) / 2;
                const spot = { x: body.x + distance * dx, y: body.y + distance * dy, w, h };
                if ( !fits( spot, layout, occupied ) ) continue;
                // Prefer leaders that point out of the orbit rather than back through the star.
                const end = distance - half;
                let score = end - start + 6 * ( 1 - Math.cos( angle - radial ) );
                if ( score >= lowest ) continue;
                for ( let t = start + 4; t < end; t += 7 ) {
                    const point = { x: body.x + t * dx, y: body.y + t * dy, w: 2, h: 2 };
                    if ( !fits( point, layout, occupied ) ) {
                        score += 42;
                        break;
                    }
                }
                if ( routes && crossesLane( spot, routes ) ) score += 23;
                if ( score >= lowest ) continue;
                lowest = score;
                best = { ...spot, body, font, mono: !titleWidth, title: !!titleWidth };
            }
        }
        if ( !best ) continue;
        labels.push( best );
        occupied.push( best );
    }
    if ( labels.length < planets.length && compact && !titleWidth ) {
        // Radial placement can leave gaps too small for the last few IDs
        // on a short screen. Pack whole columns around the same obstacles.
        const packed = packIds(
            layout,
            occupied.slice( 0, fixedCount ),
            planets,
            Math.max( 24, w - 1 ),
            font,
        );
        if ( packed.length > labels.length ) labels = packed;
    }
    shortenLeaders( labels );
    for ( const label of labels ) label.line = leader( label );
    return labels;
}

function packIds( layout, occupied, planets, w, font ) {
    const { width, height } = layout;
    const h = 24;
    const spare = ( width - 8 ) % w;
    let slots = [];
    for ( const offset of [ spare / 2, 0, spare ] ) {
        const candidates = [];
        for ( let x = w / 2 + 4 + offset; x <= width - w / 2 - 4; x += w ) {
            for ( let y = h / 2 + 4; y <= height - h / 2 - 4; y++ ) {
                const spot = { x, y, w, h };
                if ( !fits( spot, layout, occupied ) ) continue;
                candidates.push( spot );
                y += h - 1;
            }
        }
        if ( candidates.length > slots.length ) slots = candidates;
        if ( !spare || slots.length >= planets.length ) break;
    }
    const labels = [];
    for ( const body of planets ) {
        if ( !slots.length ) break;
        const cost = ( slot ) => ( slot.x - body.x ) ** 2 + ( slot.y - body.y ) ** 2;
        const nearest = slots.reduce( ( a, b ) => ( cost( a ) < cost( b ) ? a : b ) );
        labels.push( { ...nearest, body, font, mono: true } );
        slots.splice( slots.indexOf( nearest ), 1 );
    }
    return labels;
}

// Exchanging labels can shorten both paths and remove crossings without
// moving a single touch target. Each exchange strictly reduces total length.
function shortenLeaders( labels ) {
    const distance = ( a, b ) => Math.hypot( a.x - b.x, a.y - b.y );
    for ( let pass = 0; pass < 8; pass++ ) {
        let changed = false;
        for ( const [ i, a ] of labels.entries() ) {
            for ( let j = 0; j < i; j++ ) {
                const b = labels[ j ];
                const before = distance( a, a.body ) + distance( b, b.body );
                const after = distance( a, b.body ) + distance( b, a.body );
                if ( after + 0.001 >= before ) continue;
                [ a.body, b.body ] = [ b.body, a.body ];
                changed = true;
            }
        }
        if ( !changed ) break;
    }
}

function leader( { x, y, body, w, h } ) {
    const dx = x - body.x,
        dy = y - body.y;
    const length = Math.hypot( dx, dy );
    const start = ( body.r + 1 ) / length;
    const end = 1 - 0.5 / Math.max( Math.abs( dx / w ), Math.abs( dy / ( h - 4 ) ) );
    const at = ( t ) => body.x + dx * t + ' ' + ( body.y + dy * t );
    return 'M' + at( start ) + 'L' + at( end );
}
