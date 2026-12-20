import { lanes } from './atlas.js';
import { clamp, homeCamera, projectedBodies } from './layout.js';
import { groupConnections, relationTypes } from '../paper-relations.js';
import { arc, crossing } from './curves.js';

function positions( bodies ) {
    return new Map( bodies.filter( ( body ) => body.planet ).map( ( body ) => [ body.planet.id, body ] ) );
}

function starAxis( bodies ) {
    const [ a, b ] = bodies.filter( ( body ) => body.system );
    const size = Math.hypot( b.x - a.x, b.y - a.y );
    if ( size < 1 ) return { x: 1, y: 0 };
    return { x: ( b.x - a.x ) / size, y: ( b.y - a.y ) / size };
}

// Estimate clearance to a curve with a short polyline. Distances
// between sample points matter on wide screens, where the gaps between
// samples can be larger than the arrowheads themselves.
function distance( point, line ) {
    let best = Infinity;
    for ( let i = 1; i < line.length; i++ ) {
        const a = line[ i - 1 ],
            b = line[ i ];
        const x = point.x - a.x,
            y = point.y - a.y;
        const dx = b.x - a.x,
            dy = b.y - a.y;
        const t = clamp( ( x * dx + y * dy ) / ( dx * dx + dy * dy || 1 ), 0, 1 );
        best = Math.min( best, ( x - t * dx ) ** 2 + ( y - t * dy ) ** 2 );
    }
    return Math.sqrt( best );
}

function curveFor( row, bend ) {
    const { sample } = row.axis
        ? crossing( row.from, row.to, row.axis, bend )
        : arc( row.from, row.to, bend, row.directed, true );
    const line = Array.from( { length: 17 }, ( _, k ) => sample( k / 16 ) );
    return { line, sample, ratio: bend / row.length };
}

function clearsPlanets( row, line, bodies, layout ) {
    // Allow a small margin for the stroke. A planet that has no part in
    // this link must never lie under the curve on the initial map.
    for ( const p of line )
        if ( Math.min( p.x, p.y, layout.width - p.x, layout.height - p.y ) < 6 ) return false;
    return bodies.every( ( p ) => p === row.from || p === row.to || distance( p, line ) >= p.r + 4 );
}

function offsets( count, interval ) {
    // Begin on the original curve, then work outwards on alternate sides.
    const result = [ 0 ];
    for ( let i = 1; i <= count; i++ ) result.push( i * interval, -i * interval );
    return result;
}
const acrossSystems = offsets( 20, 0.5 );
const aroundTopic = offsets( 6, 1 );

function placeArrows( paths, bodies, layout, size ) {
    // Reserve a clear stretch on each link. In a dense map two links can
    // come very close over most of their length. Move the curve a little
    // if it has no room for a pointer or an arrow.
    const placed = [];
    const ideal = size * 0.9;
    // A topic ring has some very short arcs. Place those first. On a
    // two-system map keep the record order and test finer steps instead.
    const bends = layout.bridge ? acrossSystems : aroundTopic;
    if ( !layout.bridge ) paths.sort( ( a, b ) => a.length - b.length );
    for ( const row of paths ) {
        let best = -Infinity,
            choice,
            at;
        for ( const offset of bends ) {
            const penalty = Math.abs( offset ) * ( row.axis ? 0.065 : 0.21 );
            if ( ideal - penalty < best ) break;
            const bend = row.bend + offset * Math.min( size * 0.82, row.length * 0.16 );
            const path = offset ? curveFor( row, bend ) : row;
            if ( !clearsPlanets( row, path.line, bodies, layout ) ) continue;
            const margin = row.axis ? 0.62 : 0.8;
            if ( offset && placed.some( ( p ) => distance( p, path.line ) < ideal * margin ) ) continue;
            const steps = row.axis ? 40 : 20;
            for ( let i = 0; i <= steps; i++ ) {
                const t = row.axis ? 0.1 + i * 0.02 : 0.18 + i * 0.032;
                const tolerance = best + Math.abs( t - 0.5 ) + penalty;
                if ( tolerance > ideal ) continue;
                const point = path.sample( t );
                let gap = ideal;
                for ( const planet of bodies )
                    gap = Math.min(
                        gap,
                        Math.hypot( planet.x - point.x, planet.y - point.y ) - planet.hit,
                    );
                for ( const previous of placed )
                    gap = Math.min(
                        gap,
                        Math.hypot( previous.x - point.x, previous.y - point.y ) - size * 0.6,
                    );
                for ( const other of paths ) {
                    if ( gap < tolerance ) break;
                    if ( other !== row ) gap = Math.min( gap, distance( point, other.line ) );
                }
                const score = gap - Math.abs( t - 0.5 ) - penalty;
                if ( score > best ) {
                    best = score;
                    choice = path;
                    at = t;
                }
            }
            if ( best >= ideal - 0.33 ) break;
        }
        if ( choice && choice !== row ) Object.assign( row, choice );
        row.arrow = at || 0.5;
        placed.push( row.sample( row.arrow ) );
    }
}

// Plan the whole graph once, before filters. Keep the same lanes and arrow
// positions while the camera moves or one link type disappears.
const plans = new WeakMap();
function plan( layout, small ) {
    const bodies = projectedBodies( layout, homeCamera );
    const byId = positions( bodies );
    const axis = layout.bridge && starAxis( bodies );
    const paths = [];
    for ( const links of groupConnections( layout.bridge?.links || layout.topicLinks ).values() ) {
        const { from, to } = links[ 0 ];
        const a = byId.get( from ),
            b = byId.get( to );
        const dx = b.x - a.x,
            dy = b.y - a.y;
        const length = Math.hypot( dx, dy );
        const normal = ( dx * ( layout.height / 2 - a.y ) - dy * ( layout.width / 2 - a.x ) ) / length;
        // Bend the lines toward the middle of the ring to clear the planets
        // that lie on the flat side of the projected ellipse.
        const gap = Math.min( 0.36 * length, small ? 18 : 37 );
        const shift = clamp( normal / 50, -1, 1 ) * gap * ( links.length - 1 ) * 0.6;
        const pull = clamp( normal * 0.4, -0.42 * length, 0.42 * length ) + shift;
        links.forEach( ( link, i ) => {
            const directed = relationTypes[ link.type ].directed;
            const parallel = gap * ( i - ( links.length - 1 ) / 2 );
            const bend = axis ? parallel : ( pull + parallel ) * ( link.from === from ? 1 : -1 );
            const row = {
                link,
                length,
                directed,
                axis,
                bend,
                from: byId.get( link.from ),
                to: byId.get( link.to ),
            };
            paths.push( { ...row, ...curveFor( row, bend ) } );
        } );
    }
    placeArrows( paths, bodies, layout, small ? 8 : 12 );
    const table = new Map( paths.map( ( { link, ratio, arrow } ) => [ link.id, { ratio, arrow } ] ) );
    plans.set( layout, table );
    return table;
}

export function mapLanes( layout, bodies, pairs, activeId, focusId ) {
    const routes = [];
    const byId = positions( bodies );
    const axis = layout.bridge && starAxis( bodies );
    const small = Math.min( layout.width, layout.height ) < 460;
    const table = plans.get( layout ) || plan( layout, small );
    for ( const links of pairs.values() ) {
        for ( const link of links ) {
            const lane = table.get( link.id );
            if ( !lane ) continue;
            const a = byId.get( link.from ),
                b = byId.get( link.to );
            const length = Math.hypot( b.x - a.x, b.y - a.y );
            if ( length < a.r + b.r + 6 ) continue;
            const directed = relationTypes[ link.type ].directed;
            const line = axis
                ? crossing( a, b, axis, lane.ratio * length, directed && lane.arrow )
                : arc( a, b, lane.ratio * length, directed, lane.arrow );
            routes.push( {
                key: link.id,
                link,
                ...lanes[ link.type ],
                directed,
                middle: true,
                center: line.sample( lane.arrow ),
                path: line.path,
                chosen: focusId
                    ? link.id === focusId
                    : activeId === link.from || activeId === link.to,
                width: ( small ? 0.67 : 0.95 ) + link.importanceScore * ( small ? 0.27 : 0.49 ),
            } );
        }
    }
    return routes;
}
