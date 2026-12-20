import { relationTypes } from '../paper-relations.js';
import { adjacency } from './paths.js';

// A paper can have several links to the same destination. Keep their
// original endpoints when the reader follows an undirected link in reverse.
const graphs = new WeakMap();
function connections( atlas, before = false ) {
    if ( !graphs.has( atlas ) ) {
        const outgoing = adjacency( atlas.links, ( link ) => relationTypes[ link.type ].directed );
        const incoming = new Map();
        for ( const [ from, peers ] of outgoing ) {
            for ( const [ to, links ] of peers ) {
                if ( !incoming.has( to ) ) incoming.set( to, new Map() );
                incoming.get( to ).set( from, links );
            }
        }
        graphs.set( atlas, { outgoing, incoming } );
    }
    const graph = graphs.get( atlas );
    return before ? graph.incoming : graph.outgoing;
}

// A planned trip can be longer than the shortest path. Validate each
// step against the current selection before exposing any part of the trip.
export function flightPlan( atlas, ids, filters, before = false ) {
    if ( !ids.length || ids.length > atlas.planets.size || new Set( ids ).size !== ids.length ) return;
    if ( !ids.every( ( id ) => atlas.planets.has( id ) ) ) return;
    const graph = connections( atlas );
    const active = ( link ) => filters.has( link.type );
    const legs = [];
    const locked = new Set();
    for ( let i = 1; i < ids.length; i++ ) {
        const from = ids[ i - 1 ];
        const to = ids[ i ];
        const links = graph.get( from )?.get( to )?.filter( active );
        if ( !links?.length ) return;
        // Removing the only remaining type would break this step.
        const type = links[ 0 ].type;
        if ( links.every( ( row ) => row.type === type ) ) locked.add( type );
        legs.push( { from, to, links } );
    }
    const from = ids[ 0 ];
    const to = ids.at( -1 );
    // Looking for a predecessor changes only the choices. Every flight
    // follows the original arrows, including steps added at the start.
    const choices = connections( atlas, before ).get( before ? from : to );
    const links = [];
    let hidden = 0;
    for ( const [ id, rows ] of choices || [] ) {
        if ( ids.includes( id ) ) continue;
        const open = rows.filter( active );
        if ( open.length ) links.push( ...open );
        else hidden++;
    }
    return { custom: true, from, to, before, filters, trace: { ids, legs }, locked, links, hidden };
}

// The number of immediate choices is useful even when all choices have
// been visited. It can distinguish that case from a paper with no exits.
export function stopCount( atlas, id, filters, visited = [], before = false ) {
    let count = 0;
    for ( const [ to, rows ] of connections( atlas, before ).get( id ) || [] )
        if ( !visited.includes( to ) && rows.some( ( link ) => filters.has( link.type ) ) ) count++;
    return count;
}
