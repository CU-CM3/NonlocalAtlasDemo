import { connectionGeometry, connectionRoute, crossesBox } from './map-geometry.js';
import { groupConnections, paperText } from './paper-relations.js';

// A group link combines both directions. The paper records retain their direction and sources.
export function groupLinks( frames, connections, enabled ) {
    const owners = new Map();
    frames.forEach( ( frame, i ) => {
        for ( const paper of frame.paperIds ) owners.set( paper, i );
    } );
    const pairs = new Map();
    for ( const link of connections ) {
        if ( !enabled.has( link.type ) ) continue;
        const a = owners.get( link.from );
        const b = owners.get( link.to );
        if ( a === undefined || b === undefined || a === b ) continue;
        const from = Math.min( a, b );
        const to = Math.max( a, b );
        const key = from + '-' + to;
        if ( !pairs.has( key ) ) pairs.set( key, { key, from, to, links: [] } );
        pairs.get( key ).links.push( link );
    }
    return [ ...pairs.values() ];
}

// A reading note applies only while all of its supporting citations are visible.
export function groupReading( links, notes, papers ) {
    const byId = new Map( links.map( ( link ) => [ link.id, link ] ) );
    const note = notes?.find( ( entry ) => entry.edgeIds.every( ( id ) => byId.has( id ) ) );
    const example = links.find( ( link ) => link.type !== 'citation' ) || links[ 0 ];
    const examples = note ? note.edgeIds.map( ( id ) => byId.get( id ) ) : [ example ];
    const from = papers.get( example.from );
    const to = papers.get( example.to );
    const citation = example.type === 'citation';
    return {
        title:
            note?.title ??
            ( citation
                ? `${from.mapLabel || from.shortTitle} and ${to.mapLabel || to.shortTitle}`
                : example.label ),
        summary: paperText(
            note?.summary ?? ( citation ? `${from.summary} ${to.summary}` : example.detail ),
            papers,
        ),
        examples,
        others: links.filter( ( link ) => !examples.includes( link ) ),
    };
}

// Route across a clear gap when possible. Longer links run outside the intervening
// groups on separate tracks. Transpose the calculation for a vertical map.
export function overviewRoutes( frames, pairs, zoom, portrait ) {
    const boxes = frames.map( ( { x, y, w, h, inset = 0 } ) =>
        portrait
            ? { x: y + inset, y: x, w: h - inset, h: w }
            : { x, y: y + inset, w, h: h - inset },
    );
    const point = ( { x, y } ) => ( portrait ? { x: y, y: x } : { x, y } );
    const tracks = [ 0, 0 ];
    const routes = [];
    const center = ( i ) => boxes[ i ].x + boxes[ i ].w / 2;
    const span = ( pair ) => Math.abs( center( pair.to ) - center( pair.from ) );
    for ( const pair of [ ...pairs ].sort( ( a, b ) => span( a ) - span( b ) ) ) {
        const { from, to } = pair;
        const a = boxes[ from ];
        const b = boxes[ to ];
        const obstacles = boxes.filter( ( box ) => box !== a && box !== b );
        const clear = ( start, end ) => !obstacles.some( ( box ) => crossesBox( start, end, box ) );
        const x = ( Math.max( a.x, b.x ) + Math.min( a.x + a.w, b.x + b.w ) ) / 2;
        const y = ( Math.max( a.y, b.y ) + Math.min( a.y + a.h, b.y + b.h ) ) / 2;
        let path;
        if ( y > Math.max( a.y, b.y ) )
            path = [
                { x: a.x + a.w, y },
                { x: b.x, y },
            ];
        else if ( x > Math.max( a.x, b.x ) )
            path = [
                { x, y: a.y + a.h },
                { x, y: b.y },
            ];
        if ( !path || !clear( ...path ) ) {
            const choices = [];
            const between = boxes.filter( ( box ) => box.x + box.w > a.x && box.x < b.x + b.w );
            for ( const side of [ 0, 1 ] ) {
                const startY = a.y + side * a.h;
                const endY = b.y + side * b.h;
                const outside = side
                    ? Math.max( ...between.map( ( box ) => box.y + box.h ) )
                    : Math.min( ...between.map( ( box ) => box.y ) );
                const track = tracks[ side ];
                const rail = outside + ( ( side ? 1 : -1 ) * ( 18 + 20 * track ) ) / zoom;
                const offset = Math.max( -0.32, 0.27 - 0.16 * track );
                const start = { x: center( from ) + a.w * offset, y: startY };
                const end = { x: center( to ) - b.w * offset, y: endY };
                const left = { x: start.x, y: rail };
                const right = { x: end.x, y: rail };
                if ( !clear( start, left ) || !clear( right, end ) ) continue;
                choices.push( {
                    side,
                    cost: ( track * 150 ) / zoom + Math.abs( rail - startY ) + Math.abs( rail - endY ),
                    path: [ start, left, right, end ],
                } );
            }
            const best = choices.sort( ( a, b ) => a.cost - b.cost )[ 0 ];
            if ( best ) {
                tracks[ best.side ]++;
                path = best.path;
            } else path = connectionRoute( a, b, obstacles );
        }
        const points = path.map( point );
        routes.push( {
            ...pair,
            first: frames[ from ].name,
            second: frames[ to ].name,
            width: ( 0.9 + Math.sqrt( pair.links.length ) * 0.48 ) / zoom,
            points,
            d: points.map( ( p, i ) => ( i ? 'L' : 'M' ) + p.x + ',' + p.y ).join( ' ' ),
        } );
    }
    for ( const route of routes ) route.badge = placeCount( route, routes, zoom );
    return routes;
}

function placeCount( route, routes, zoom ) {
    const { points } = route;
    const mid = Math.floor( points.length / 2 );
    const start = points[ mid - 1 ];
    const end = points[ mid ];
    const dx = end.x - start.x;
    const dy = end.y - start.y;
    const scale = Math.min( 1 / zoom, Math.hypot( dx, dy ) / 25 );
    const r = 13 * scale;
    // Move a count along its line if the midpoint would obscure a crossing.
    const fraction =
        [ 0.5, 0.4, 0.6, 0.3, 0.7 ].find( ( t ) => {
            const x = start.x + t * dx;
            const y = start.y + t * dy;
            const box = { x: x - r, y: y - r, w: 2 * r, h: 2 * r };
            return !routes.some(
                ( other ) =>
                    other !== route &&
                    other.points.some( ( p, i, path ) => i && crossesBox( path[ i - 1 ], p, box ) ),
            );
        } ) ?? 0.5;
    return `translate(${start.x + fraction * dx} ${start.y + fraction * dy}) scale(${scale})`;
}

function containsBox( frame, box ) {
    return (
        box.x >= frame.x &&
        box.y >= frame.y &&
        box.x + box.w <= frame.x + frame.w &&
        box.y + box.h <= frame.y + frame.h
    );
}

// Each paper maps to itself or to its outermost visible folded group.
export function groupedConnectionGeometry(
    connections,
    positions,
    representatives,
    zoom,
    labelBoxes = [],
    groupFrames = [],
    requestedIds = null,
) {
    const keys = new Map();
    const boxes = new Map();
    for ( const [ id, box ] of positions ) {
        // The shared router uses "|" between endpoint names. Keep its keys unambiguous.
        const key =
            typeof id === 'string'
                ? 's' + id.replaceAll( '%', '%25' ).replaceAll( '|', '%7C' )
                : String( keys.size );
        keys.set( id, key );
        boxes.set( key, box );
    }

    const projected = [];
    for ( const { id, type, from, to } of connections ) {
        const source = keys.get( representatives.get( from ) );
        const target = keys.get( representatives.get( to ) );
        if ( source !== undefined && target !== undefined && source !== target )
            projected.push( { id, type, from: source, to: target } );
    }

    const result = new Map();
    // Folded groups already serve as endpoint boxes.
    const endpointBoxes = new Set( boxes.values() );
    const openFrames = groupFrames.filter( ( frame ) => !endpointBoxes.has( frame ) );
    for ( const lanes of groupConnections( projected ).values() ) {
        // Route the complete bundle so lanes stay fixed when a filter reveals another edge.
        if ( requestedIds && !lanes.some( ( { id } ) => requestedIds.has( id ) ) ) continue;
        const source = boxes.get( lanes[ 0 ].from );
        const target = boxes.get( lanes[ 0 ].to );
        // Keep even the outer lanes on the smaller frame when many papers share endpoints.
        const halfSpan = 0.4 * Math.min( source.w, source.h, target.w, target.h );
        const laneZoom = Math.max( zoom, ( 7 * ( lanes.length - 1 ) ) / halfSpan );
        const otherFrames = openFrames.filter(
            ( frame ) => !containsBox( frame, source ) && !containsBox( frame, target ),
        );
        // A route that clears an entire group also clears each paper inside it.
        const routeBoxes = new Map(
            [ ...boxes ].filter( ( [ , box ] ) => !otherFrames.some( ( frame ) => containsBox( frame, box ) ) ),
        );
        const geometry = connectionGeometry(
            lanes,
            routeBoxes,
            zoom,
            [ ...labelBoxes, ...otherFrames ],
            laneZoom,
        );
        for ( const [ id, line ] of geometry ) result.set( id, line );
    }
    return result;
}
