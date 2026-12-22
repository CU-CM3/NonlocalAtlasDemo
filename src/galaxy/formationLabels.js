import { relationTypes } from '../paper-relations.js';
import { arc } from './curves.js';
import { clamp } from './layout.js';

function lineGap( a, b, p ) {
    const dx = b.x - a.x;
    const dy = b.y - a.y;
    const t = clamp( ( ( p.x - a.x ) * dx + ( p.y - a.y ) * dy ) / ( dx * dx + dy * dy || 1 ), 0, 1 );
    return Math.hypot( p.x - a.x - dx * t, p.y - a.y - dy * t );
}

function boxGap( a, b ) {
    const x = Math.max( 0, Math.abs( a.x - b.x ) - a.w / 2 );
    const y = Math.max( 0, Math.abs( a.y - b.y ) - a.h / 2 );
    return Math.hypot( x, y );
}

// A label follows its own paper. Prefer opposite sides of the pair. Keep
// the same offset during motion while the leader and the label remain clear.
export function tagPositions( layout, frame, focus, index, anchor, wide ) {
    const { width, height } = layout;
    const world = focus[ index ];
    const compact = width < 420 && height < 185;
    const w = compact ? 44 : width < 420 || height < 250 ? 82 : 100;
    const h = compact ? 24 : height < 250 ? 28 : 32;
    const sign = index === 0 ? -1 : 1;
    const dx = w / 2 + world.r + 21;
    const dy = h / 2 + world.r + 18 + 14 * frame.fade.titles;
    const axis = frame.axis;
    const rows = [];
    const marginX = w / 2 + 5,
        marginY = h / 2 + 5;
    function add( px, py ) {
        const x = clamp( px, marginX, width - marginX );
        const y = clamp( py, marginY, height - marginY );
        const tag = { world, x, y, w, h, slot: rows.length };
        let cost = Math.min( rows.length, 16 ) + Math.hypot( x - world.x, y - world.y ) / 12;
        for ( const p of frame.points ) {
            if ( p.inactive ) continue;
            const gap = boxGap( tag, p ) - p.r;
            // A narrow strip along the edge can be the only way past a
            // moving planet. Keep the six pixels required during travel.
            if ( focus.includes( p ) && gap < 9 )
                cost += wide && anchor && gap >= 6.5 ? ( 9 - gap ) * 150 : 5000;
            else if ( gap < 2 ) cost += !anchor && gap < 0 ? 1400 : 380;
            if ( p !== world && lineGap( world, tag, p ) < p.r + 3 )
                cost += focus.includes( p ) ? 1100 : 6;
        }
        if (
            frame.fade.axis &&
            x - w / 2 < axis.start.x + 8 &&
            y > axis.end.y - 24 &&
            y < axis.start.y + 24
        )
            cost += 120;
        if ( frame.fade.titles )
            for ( const area of frame.areas )
                if (
                    area.font >= 10 &&
                    Math.abs( x - area.title.x ) < ( area.width + w ) / 2 &&
                    Math.abs( y - area.title.y ) < ( area.font + h ) / 2 + 2
                )
                    cost += 120;
        rows.push( { ...tag, cost } );
    }
    if ( anchor ) add( anchor.x, anchor.y );
    for ( const r of [ 1, 1.7 ] )
        for ( const [ u, v ] of [
            [ 0, 1 ],
            [ 1, 0 ],
            [ -1, 0 ],
            [ 0, -1 ],
            [ 0.89, 0.86 ],
            [ -0.89, 0.86 ],
            [ 0.89, -0.86 ],
            [ -0.89, -0.86 ],
        ] )
            add( world.x + u * sign * r * dx, world.y + v * sign * r * dy );
    // The original year camera can place a paper in a tight row. Search
    // along the empty margins only if no nearby slot clears the other papers.
    if ( wide && anchor ) {
        for ( const direction of [ -1, 1 ] ) {
            add( world.x, world.y + ( h / 2 + world.r + 9.5 ) * direction );
            add( world.x + ( w / 2 + world.r + 9.5 ) * direction, world.y );
        }
        const xs = [ world.x, marginX, width - marginX ];
        const ys = [ world.y, marginY, height - marginY ];
        for ( const p of focus ) {
            const across = w / 2 + p.r + 9.25;
            const down = h / 2 + p.r + 9.25;
            xs.push( p.x - across, p.x + across );
            ys.push( p.y - down, p.y + down );
        }
        for ( const x of xs ) for ( const y of ys ) add( x, y );
    } else if ( wide ) {
        for ( const y of [ marginY, height - marginY ] ) {
            add( world.x, y );
            for ( let x = marginX; x < width - marginX; x += w / 2 ) add( x, y );
        }
        for ( const x of [ marginX, width - marginX ] ) {
            add( x, world.y );
            for ( let y = marginY; y < height; y += h * 0.82 ) add( x, y );
        }
    }
    return rows;
}

function bestPair( [ first, second ] ) {
    if ( !second ) return [ first.reduce( ( a, b ) => ( a.cost < b.cost ? a : b ) ) ];
    let best = Infinity;
    let pair;
    for ( const a of first )
        for ( const b of second ) {
            let score = a.cost + b.cost;
            if ( score >= best ) continue;
            if ( Math.abs( a.x - b.x ) < a.w + 6 && Math.abs( a.y - b.y ) < a.h + 6 ) score += 20000;
            if ( score >= best ) continue;
            if ( lineGap( a.world, a, b ) < a.h || lineGap( b.world, b, a ) < a.h ) score += 200;
            if ( score < best ) {
                pair = [ a, b ];
                best = score;
            }
        }
    return pair;
}

export function formationLabels( layout, frame, ids ) {
    const focus = ids.map( ( id ) => frame.points.find( ( p ) => p.planet?.id === id ) );
    const options = ( wide ) =>
        focus.map( ( _, i ) => tagPositions( layout, frame, focus, i, null, wide ) );
    const pair = bestPair( options( false ) );
    return pair.some( ( tag ) => tag.cost >= 100 ) ? bestPair( options( true ) ) : pair;
}

// A link must clear the other worlds. A straight line between two cards
// in the same column can pass through several unrelated papers.
export function formationLanes( layout, frame, labels, links ) {
    if ( !links.length || labels.length < 2 ) return [];
    const [ a, b ] = labels.map( ( { world } ) => ( { ...world, r: world.r + 3 } ) );
    const length = Math.hypot( b.x - a.x, b.y - a.y ) - a.r - b.r;
    if ( length < 26 + links.length * 6 ) return [];
    const boxes = [ ...labels ];
    const disks = [];
    for ( const p of frame.points ) {
        if ( p.inactive || p.key === a.key || p.key === b.key ) continue;
        disks.push( { x: p.x, y: p.y, r: p.r * ( p.ring ? 1.4 : 1 ) + 3 } );
        if ( frame.fade.titles && p.r >= 10 ) boxes.push( { x: p.x + p.r + 11, y: p.y, w: 22, h: 12 } );
    }
    if ( frame.fade.titles )
        for ( const area of frame.areas )
            if ( area.font >= 10 ) boxes.push( { ...area.title, w: area.width, h: area.font } );

    // Sample short chords. Each quadratic differs from its chords by at
    // most half the control offset divided by the square of the step count.
    function clear( { sample } ) {
        const steps = 24;
        let prev = sample( 0 );
        for ( let i = 1; i <= steps; i++ ) {
            const p = sample( i / steps );
            if ( p.x < 4 || p.y < 4 || p.x > layout.width - 4 || p.y > layout.height - 4 )
                return false;
            const gap = Math.abs( i - steps / 2 ) <= 1 ? 3 : 0;
            for ( const disk of disks ) {
                if (
                    Math.min( prev.x, p.x ) > disk.x + disk.r + gap ||
                    Math.max( prev.x, p.x ) < disk.x - disk.r - gap ||
                    Math.min( prev.y, p.y ) > disk.y + disk.r + gap ||
                    Math.max( prev.y, p.y ) < disk.y - disk.r - gap
                )
                    continue;
                if ( lineGap( prev, p, disk ) < disk.r + gap ) return false;
            }
            for ( const box of boxes )
                if (
                    Math.min( prev.x, p.x ) < box.x + box.w / 2 + 2 + gap &&
                    Math.max( prev.x, p.x ) > box.x - box.w / 2 - 2 - gap &&
                    Math.min( prev.y, p.y ) < box.y + box.h / 2 + 2 + gap &&
                    Math.max( prev.y, p.y ) > box.y - box.h / 2 - 2 - gap
                )
                    return false;
            prev = p;
        }
        return true;
    }
    const bends = [];
    const spacing = clamp( length * 0.24, 17, 32 );
    const limit = Math.min( 210, length * 0.94 );
    for ( let i = 0; i <= 16 && bends.length < links.length; i++ ) {
        const bend = Math.ceil( i / 2 ) * spacing * ( i % 2 ? -1 : 1 );
        if ( Math.abs( bend ) > limit ) break;
        if ( clear( arc( a, b, bend, true, true ) ) ) bends.push( bend );
    }
    // A paper between two areas can obstruct a whole lane. Try the spaces
    // between lanes while keeping the arrowheads at least eight pixels apart.
    for ( let i = 0; bends.length < links.length && ( i + 0.5 ) * spacing <= limit; i++ ) {
        for ( const sign of [ -1, 1 ] ) {
            const bend = sign * ( i + 0.5 ) * spacing;
            if (
                bends.every( ( other ) => Math.abs( bend - other ) >= 16 ) &&
                clear( arc( a, b, bend, true, true ) )
            )
                bends.push( bend );
            if ( bends.length === links.length ) break;
        }
    }
    // Keep every record in the list even when there is no safe route on screen.
    if ( bends.length !== links.length ) return [];
    bends.sort( ( x, y ) => x - y );
    return links.map( ( link, index ) => {
        const bend = bends[ index ];
        const directed = relationTypes[ link.type ].directed;
        const forward = link.from === a.planet.id;
        const route = forward ? arc( a, b, bend, directed, true ) : arc( b, a, -bend, directed, true );
        return { link, ...route, directed };
    } );
}
