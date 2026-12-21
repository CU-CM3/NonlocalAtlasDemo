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

// A topic or bridge lane is interactive and must stay clear of every body.
// A preview is masked at each planet. Allow a hidden stretch only if needed.
function obstruction( row, line, bodies, layout, preview ) {
    let cost = 0;
    for ( const p of line ) {
        if ( Math.min( p.x, p.y, layout.width - p.x, layout.height - p.y ) >= 6 ) continue;
        if ( !preview ) return Infinity;
        cost = 4;
        break;
    }
    for ( const p of bodies ) {
        if ( p === row.from || p === row.to || distance( p, line ) >= p.r + 4 ) continue;
        if ( !preview ) return Infinity;
        cost += p.system ? 12 : 8;
    }
    return cost;
}

function offsets( count, interval ) {
    // Begin on the original curve, then work outwards on alternate sides.
    const result = [ 0 ];
    for ( let i = 1; i <= count; i++ ) result.push( i * interval, -i * interval );
    return result;
}
const acrossSystems = offsets( 20, 0.5 );
const aroundTopic = offsets( 6, 1 );

// Keep the original orbits in a preview. Reserve a separate path for each
// record, even if the same pair also shares a problem or a method.
export function previewLanes( layout, bodies, pairs, id, boxes = [], paired = false ) {
    const byId = positions( bodies );
    const paths = [];
    for ( const links of pairs.values() ) {
        const { from, to } = links[ 0 ];
        if ( from !== id && to !== id ) continue;
        const a = byId.get( from ),
            b = byId.get( to );
        if ( !a || !b ) continue;
        const length = Math.hypot( a.x - b.x, a.y - b.y );
        // A selected pair can use a longer arc around two close planets.
        // Leave the gap free of markers when their limbs nearly touch.
        const clearance = length - a.r - b.r;
        if ( clearance < ( paired ? 3 : 12 ) ) continue;
        const span = Math.max( 1, clearance - 8 );
        // When only two planets are selected, leave space between the
        // routes for their names and separate click targets.
        const gap = paired ? Math.min( 118, length * 0.36 ) : Math.min( 36, length * 0.24 );
        const base = paired && links.length > 1 ? 0 : Math.min( length * 0.13, 90 );
        const near = Math.min( 0.5, 0.13 + 13 / span );
        // Swapping the two paper selectors must not flip the curves.
        const anchor = paired ? ( from < to ? from : to ) : id;
        links.forEach( ( link, i ) => {
            const bend = base + gap * ( i - ( links.length - 1 ) / 2 );
            const row = {
                link,
                length,
                directed: relationTypes[ link.type ].directed,
                from: byId.get( link.from ),
                to: byId.get( link.to ),
                bend: link.from === anchor ? bend : -bend,
                parallel: links.length > 1,
                // Keep arrows away from the crowded end at the focus planet.
                preferred: paired ? 0.68 : link.from === id ? 1 - near : near,
            };
            paths.push( { ...row, ...curveFor( row, row.bend ) } );
        } );
    }
    placeArrows( paths, bodies, layout, 10, boxes, paired );
    // If two projected planets overlap, the dashed peer ring and the complete
    // list of counts remain. Never turn a citation into a line without an arrow.
    return paths
        .filter( ( row ) => row.arrow )
        .map( ( { link, from, to, length, ratio, directed, arrow, sample, line } ) => ( {
            link,
            line,
            sample,
            ...lanes[ link.type ],
            path: arc( from, to, ratio * length, directed, arrow ).path,
            arrow: directed,
            center: sample( arrow ),
        } ) );
}

export function crossesLane( point, routes ) {
    return routes.some( ( route ) => distance( point, route.line ) < 13 );
}

// A clipped arrow could make a directed link look undirected.
function markerSpace( point, bodies, placed, size, preview ) {
    let gap = size * 0.9;
    for ( const p of bodies ) {
        const d = Math.hypot( p.x - point.x, p.y - point.y );
        if ( preview && d < p.r + 9 ) return -Infinity;
        gap = Math.min( gap, d - p.hit );
    }
    for ( const p of placed ) {
        const d = Math.hypot( p.x - point.x, p.y - point.y );
        if ( preview && d < 12 ) return -Infinity;
        gap = Math.min( gap, d - size * 0.6 );
    }
    return gap;
}

function placeArrows( paths, bodies, layout, size, boxes, paired ) {
    // Reserve a clear stretch on each link. In a dense map two links can
    // come very close over most of their length. Move the curve a little
    // if it has no room for a pointer or an arrow.
    const placed = [];
    const ideal = size * 0.9;
    const names = boxes?.filter( ( box ) => box.body?.system );
    // A topic ring has some very short arcs. Place those first. On a
    // two-system map keep the record order and test finer steps instead.
    const bends = layout.bridge || paired ? acrossSystems : aroundTopic;
    if ( !layout.bridge ) paths.sort( ( a, b ) => a.length - b.length );
    for ( const row of paths ) {
        const step = boxes
            ? clamp( row.length * 0.1, paired ? size : 0, 60 )
            : Math.min( size * 0.82, row.length * 0.16 );
        let best = -Infinity,
            choice,
            at;
        for ( const offset of bends ) {
            let penalty = Math.abs( offset ) * ( row.axis ? 0.065 : 0.21 );
            if ( ideal - penalty < best ) break;
            const bend = row.bend + offset * step;
            const path = offset ? curveFor( row, bend ) : row;
            penalty += obstruction( row, path.line, bodies, layout, boxes );
            // Keep enough space in the middle for distinct labels and hit areas.
            if ( paired && row.parallel ) {
                const gap = Math.min( 62, row.length * 0.23 );
                for ( const other of paths )
                    if ( other !== row )
                        penalty += Math.max( 0, gap - distance( path.sample( 0.5 ), other.line ) ) * 0.15;
            }
            if ( !Number.isFinite( penalty ) || ideal - penalty < best ) continue;
            if (
                names?.some( ( box ) =>
                    path.line.some(
                        ( p ) =>
                            Math.abs( p.x - box.x ) < box.w / 2 && Math.abs( p.y - box.y ) < box.h / 2,
                    ),
                )
            )
                penalty += 4;
            const margin = row.axis ? 0.62 : 0.8;
            if (
                ( offset || row.parallel ) &&
                placed.some( ( p ) => distance( p, path.line ) < ideal * margin )
            )
                continue;
            const steps = row.axis ? 40 : 20;
            for ( let i = 0; i <= steps; i++ ) {
                const t = row.axis ? 0.1 + i * 0.02 : 0.18 + i * 0.032;
                const bias = Math.abs( t - ( row.preferred ?? 0.5 ) );
                const tolerance = best + bias + penalty;
                if ( tolerance > ideal ) continue;
                const point = path.sample( t );
                if (
                    boxes &&
                    ( Math.min( point.x, point.y, layout.width - point.x, layout.height - point.y ) <
                        8 ||
                        boxes.some(
                            ( box ) =>
                                Math.abs( point.x - box.x ) < box.w / 2 + size &&
                                Math.abs( point.y - box.y ) < box.h / 2 + size,
                        ) )
                )
                    continue;
                let gap = markerSpace( point, bodies, placed, size, boxes && row.directed );
                for ( const other of paths ) {
                    if ( gap < tolerance ) break;
                    if ( other !== row ) gap = Math.min( gap, distance( point, other.line ) );
                }
                const score = gap - bias - penalty;
                if ( score > best ) {
                    best = score;
                    choice = path;
                    at = t;
                }
            }
            if ( best >= ideal - 0.33 ) break;
        }
        if ( choice && choice !== row ) Object.assign( row, choice );
        row.arrow = at ?? ( boxes ? null : 0.5 );
        if ( row.arrow ) placed.push( row.sample( row.arrow ) );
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
