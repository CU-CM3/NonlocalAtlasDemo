import { parallelRoute } from './map-geometry.js';
import { relationTypes } from './paper-relations.js';

// Width measures the number of records on this section, including at the group scale.
export function roadWidth( count ) {
    return 1.45 + 1.1 * Math.log2( count );
}

function laneKey( link, reverse ) {
    return link.type + ( relationTypes[ link.type ].directed && reverse ? '-' : '+' );
}

function pathData( points ) {
    return points.map( ( p, i ) => ( i ? 'L' : 'M' ) + p.x + ',' + p.y ).join( ' ' );
}

// Keep chevrons clear of junctions and of the group count on long routes.
function arrowPath( a, b, position, half ) {
    const dx = b.x - a.x;
    const dy = b.y - a.y;
    const length = Math.hypot( dx, dy );
    const x = a.x + dx * position;
    const y = a.y + dy * position;
    const ux = ( dx * half ) / length;
    const uy = ( dy * half ) / length;
    return pathData( [
        { x: x - ux - uy, y: y - uy + ux },
        { x: x + ux, y: y + uy },
        { x: x - ux + uy, y: y - uy - ux },
    ] );
}

function road( links, paths, zoom, spacing, group ) {
    const type = links[ 0 ].type;
    const directed = relationTypes[ type ].directed;
    const width = Math.min( roadWidth( links.length ) / zoom, spacing * 0.76 );
    const arrows = [];
    let extent = 0;
    const half = Math.min( 3.2 / zoom, spacing * 0.4 );
    for ( const path of paths ) {
        for ( let i = 1; i < path.length; i++ ) {
            const a = path[ i - 1 ];
            const b = path[ i ];
            const length = Math.hypot( b.x - a.x, b.y - a.y ) * zoom;
            extent += length;
            if ( !directed || length < 12 || ( path.length > 2 && length < 55 ) ) continue;
            if ( length > 360 ) {
                arrows.push( arrowPath( a, b, 0.22, half ), arrowPath( a, b, 0.82, half ) );
            } else {
                const position = group && path.length > 2 ? 0.22 : length > 22 ? 0.61 : 0.5;
                arrows.push( arrowPath( a, b, position, half ) );
            }
        }
    }
    return {
        key: JSON.stringify( links.map( ( link ) => link.id ) ),
        links,
        type,
        directed,
        group,
        d: paths.map( pathData ).join( ' ' ),
        arrowD: arrows.join( ' ' ),
        width,
        extent,
        hitWidth: Math.min( 16 / zoom, spacing ),
    };
}

// Each group pair already has a clear route. Split it into parallel lanes while keeping
// the original count and group reading available for the whole pair.
export function groupRoads( routes, frames, zoom ) {
    const roads = [];
    const counts = [];
    const bounds = ( { x, y, w, h, inset = 0 } ) => ( { x, y: y + inset, w, h: h - inset } );
    for ( const route of routes ) {
        const a = frames[ route.from ];
        const b = frames[ route.to ];
        const reverse = ( link ) =>
            relationTypes[ link.type ].directed && !a.paperIds.includes( link.from );
        const lanes = Object.groupBy( route.links, ( link ) => laneKey( link, reverse( link ) ) );
        const keys = Object.keys( lanes ).sort();
        const spacing = ( keys.length === 1 ? 16 : 8 ) / zoom;
        keys.forEach( ( key, i ) => {
            const links = lanes[ key ];
            const offset = ( i - ( keys.length - 1 ) / 2 ) * spacing;
            const points = parallelRoute( route.points, bounds( a ), bounds( b ), offset );
            const back = reverse( links[ 0 ] );
            if ( back ) points.reverse();
            roads.push( {
                ...road( links, [ points ], zoom, spacing, true ),
                first: back ? b.name : a.name,
                second: back ? a.name : b.name,
                pair: route.key,
            } );
        } );
        // A short crossing needs its full length for the arrows and the pointer targets.
        let badge = route.badge;
        if ( route.points.length === 2 ) {
            const [ p, q ] = route.points;
            const horizontal = Math.abs( q.x - p.x ) > Math.abs( q.y - p.y );
            const move = 20 / zoom + ( ( keys.length - 1 ) * spacing ) / 2;
            badge =
                ( horizontal ? 'translate(0 -' + move + ')' : 'translate(' + move + ' 0)' ) +
                ' ' +
                badge;
        }
        counts.push( { ...route, badge } );
    }
    return { roads, counts };
}

// A street is a continuous run of collinear spans. Its lane order is constant even
// when some of the links turn off. At each bend the two offsets meet at one corner.
function streetsFor( routes, dots ) {
    const lines = new Map();
    for ( const { link, points } of routes ) {
        const path = points.map( ( p ) => ( { ...p } ) );
        path[ 0 ].dot = dots?.get( link.from );
        path.at( -1 ).dot = dots?.get( link.to );
        for ( let i = 1; i < path.length; i++ ) {
            const a = path[ i - 1 ];
            const b = path[ i ];
            const axis = a.x === b.x ? 'y' : 'x';
            const normal = axis === 'y' ? 'x' : 'y';
            const key = normal + a[ normal ];
            if ( !lines.has( key ) ) lines.set( key, [] );
            const back = a[ axis ] > b[ axis ];
            // Two displaced bends must never pass each other on a short connecting leg.
            const before = i > 1 ? Math.abs( a[ normal ] - path[ i - 2 ][ normal ] ) : Infinity;
            const after =
                i + 1 < path.length ? Math.abs( b[ normal ] - path[ i + 1 ][ normal ] ) : Infinity;
            const clearance = Math.min(
                32,
                before * ( i === 2 ? 0.8 : 0.45 ),
                after * ( i === path.length - 2 ? 0.8 : 0.45 ),
                ( a.dot?.w ?? Infinity ) * 0.4,
                ( b.dot?.w ?? Infinity ) * 0.4,
            );
            lines.get( key ).push( {
                link,
                axis,
                normal,
                clearance,
                lane: laneKey( link, back ),
                back,
                start: back ? b : a,
                end: back ? a : b,
            } );
        }
    }
    const streets = [];
    for ( const spans of lines.values() ) {
        const { axis } = spans[ 0 ];
        spans.sort( ( a, b ) => a.start[ axis ] - b.start[ axis ] );
        let last = -Infinity;
        for ( const span of spans ) {
            if ( span.start[ axis ] > last ) streets.push( [] );
            streets.at( -1 ).push( span );
            last = Math.max( last, span.end[ axis ] );
        }
    }
    return streets;
}

// Split exactly where a record enters or leaves the lane. A crossing at right angles
// has no effect. Shared stretches with the same members use a single keyboard stop.
function splitLane( spans, spacing, sections ) {
    const { axis, normal, back } = spans[ 0 ];
    const at = ( value ) => ( { [ axis ]: value, [ normal ]: spans[ 0 ].start[ normal ] } );
    const events = [];
    for ( const { start, end, link } of spans ) {
        events.push( { x: start[ axis ], link, enter: true }, { x: end[ axis ], link, enter: false } );
    }
    events.sort( ( a, b ) => a.x - b.x );
    const members = new Set();
    let previous;
    for ( const { x, link, enter } of events ) {
        if ( x > previous && members.size ) {
            const links = [ ...members ].sort( ( a, b ) => a.id.localeCompare( b.id ) );
            const key = JSON.stringify( links.map( ( l ) => l.id ) );
            if ( !sections.has( key ) ) sections.set( key, { links, paths: [], spacing } );
            const section = sections.get( key );
            section.spacing = Math.min( section.spacing, spacing );
            section.paths.push( back ? [ at( x ), at( previous ) ] : [ at( previous ), at( x ) ] );
        }
        if ( enter ) members.add( link );
        else members.delete( link );
        previous = x;
    }
}

export function paperRoads( routes, zoom, dots ) {
    const lanes = [];
    for ( const street of streetsFor( routes, dots ) ) {
        const groups = Object.groupBy( street, ( span ) => span.lane );
        const keys = Object.keys( groups ).sort();
        // Keep the outermost lane inside the gutter, including when zoomed out.
        const maxOffset = Math.min( ...street.map( ( span ) => span.clearance ) );
        const spacing =
            keys.length === 1 ? 16 / zoom : Math.min( 9 / zoom, ( 2 * maxOffset ) / ( keys.length - 1 ) );
        keys.forEach( ( key, i ) => {
            const spans = groups[ key ];
            const offset = ( i - ( keys.length - 1 ) / 2 ) * spacing;
            for ( const { start, end, normal } of spans ) {
                start[ normal ] += offset;
                end[ normal ] += offset;
                // Side ports meet the circular dot at the height of the displaced lane.
                if ( dots ) {
                    for ( const p of [ start, end ] ) {
                        const box = p.dot;
                        if ( !box ) continue;
                        const r = box.w / 2;
                        const center = box.x + r;
                        p.x = center + Math.sign( p.x - center ) * Math.sqrt( r * r - offset * offset );
                    }
                }
            }
            lanes.push( { spans, spacing } );
        } );
    }
    const sections = new Map();
    for ( const { spans, spacing } of lanes ) splitLane( spans, spacing, sections );
    // At intersections, draw the shortest sections last so long hit areas cannot cover them.
    return [ ...sections.values() ]
        .map( ( { links, paths, spacing } ) => road( links, paths, zoom, spacing, false ) )
        .sort( ( a, b ) => b.extent - a.extent );
}
