import { relationTypes } from '../paper-relations.js';

// A step can carry several records. Count a sequence once even when more
// than one record connects the same pair. Each map sets its direction rule.
export function adjacency( links, directed ) {
    const graph = new Map();
    function connect( from, to, link ) {
        if ( !graph.has( from ) ) graph.set( from, new Map() );
        const next = graph.get( from );
        if ( !next.has( to ) ) next.set( to, [] );
        next.get( to ).push( link );
    }
    for ( const link of links ) {
        connect( link.from, link.to, link );
        if ( !directed( link ) ) connect( link.to, link.from, link );
    }
    return graph;
}

// Follow the arrows for citations and frameworks on the paper map.
export function reachablePapers( links, from ) {
    const graph = adjacency( links, ( link ) => relationTypes[ link.type ].directed );
    return reachableNodes( graph, from );
}

// Scientific importance and check status have no effect on distance.
export function reachableNodes( graph, from ) {
    const seen = new Map( [ [ from, { distance: 0, count: 1, parents: [] } ] ] );
    const queue = [ from ];
    for ( const id of queue ) {
        const current = seen.get( id );
        const edges = graph.get( id );
        if ( !edges ) continue;
        for ( const next of [ ...edges.keys() ].sort() ) {
            if ( !seen.has( next ) ) {
                seen.set( next, { distance: current.distance + 1, count: 0, parents: [] } );
                queue.push( next );
            }
            const target = seen.get( next );
            if ( target.distance !== current.distance + 1 ) continue;
            target.count += current.count;
            target.parents.push( { from: id, to: next, links: edges.get( next ) } );
        }
    }
    return seen;
}

export function shortestPath( links, from, to, option = 1 ) {
    return selectPath( reachablePapers( links, from ), from, to, option );
}

// Pick a tour from the current collection. Prefer several steps, different
// link types and different areas. Use the first shortest path for each pair
// so the example never needs to enumerate a large set of alternatives.
export function examplePath( links, planets ) {
    const graph = adjacency( links, ( link ) => relationTypes[ link.type ].directed );
    let best;
    for ( const from of graph.keys() ) {
        const reachable = reachableNodes( graph, from );
        for ( const [ to, { distance } ] of reachable ) {
            if ( !distance || distance < ( best?.distance || 0 ) ) continue;
            const { ids, legs } = selectPath( reachable, from, to, 1 );
            const types = new Set( legs.flatMap( ( leg ) => leg.links.map( ( record ) => record.type ) ) )
                .size;
            const systems = new Set( ids.map( ( id ) => planets.get( id ).system ) ).size;
            if (
                !best ||
                distance > best.distance ||
                types > best.types ||
                ( types === best.types && systems > best.systems )
            )
                best = { from, to, distance, types, systems };
        }
    }
    return best;
}

export function selectPath( seen, from, to, option ) {
    const count = seen.get( to )?.count || 0;
    if ( !count ) return { count, ids: [ from, to ], legs: [] };
    // Recover only the requested path. A dense graph can have many equal alternatives.
    let index = option >= 1 && option <= count ? option : 1;
    const legs = [];
    let id = to;
    while ( id !== from ) {
        const step = seen.get( id ).parents.find( ( parent ) => {
            const total = seen.get( parent.from ).count;
            if ( index <= total ) return true;
            index -= total;
            return false;
        } );
        legs.unshift( step );
        id = step.from;
    }
    return { count, ids: [ from, ...legs.map( ( leg ) => leg.to ) ], legs };
}

// Preserve the direction and every active type. Among the four link types,
// find all ways to restore a path with the fewest extra types. A shorter path
// breaks a tie. Offer the reverse direction only if no forward path exists.
// For two saved papers with no filter, show both directions when possible.
export function pathChoices( links, from, to, filters ) {
    const types = Object.keys( relationTypes );
    const active = filters || new Set( types );
    const hidden = types.filter( ( type ) => !active.has( type ) );
    const additions = hidden
        .reduce( ( groups, type ) => groups.concat( groups.map( ( row ) => [ ...row, type ] ) ), [ [] ] )
        .sort( ( a, b ) => a.length - b.length );
    function choices( start, end ) {
        const full = reachablePapers( links, start ).get( end );
        if ( !full ) return [];
        const results = [];
        for ( const added of additions ) {
            if ( results.length && added.length > results[ 0 ].added.length ) break;
            const enabled = new Set( [ ...active, ...added ] );
            const path =
                added.length === hidden.length
                    ? full
                    : reachablePapers(
                          links.filter( ( link ) => enabled.has( link.type ) ),
                          start,
                      ).get( end );
            if ( !path ) continue;
            results.push( { from: start, to: end, added, enabled, distance: path.distance } );
        }
        return results.sort( ( a, b ) => a.distance - b.distance );
    }
    const forward = choices( from, to );
    return filters && forward.length ? forward : [ ...forward, ...choices( to, from ) ];
}
