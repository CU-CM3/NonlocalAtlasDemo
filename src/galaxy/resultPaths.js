import { adjacency, reachableNodes, selectPath } from './paths.js';
import { sourceSites } from './resultLinks.js';

export const mentionStyle = { color: '#ffe7b5', dash: '' };
export const recordKey = ( step, i ) => 'record-' + step + '-' + i;

// A result path is a reading order. Readers can inspect a passage from
// either end. Keep the original record to show who names whom, including
// two separate passages that point in opposite directions.
const graphs = new WeakMap();
export function resultGraph( atlas ) {
    if ( !graphs.has( atlas ) ) {
        const planets = atlas.systems.flatMap( ( area ) => area.planets );
        graphs.set( atlas, buildResultGraph( planets, atlas.network.records ) );
    }
    return graphs.get( atlas );
}

// Both views use the same graph. The reader supplies the versioned results
// for each paper without constructing any planet surfaces or camera data.
export function buildResultGraph( planets, links ) {
    const byPaper = new Map( planets.map( ( planet ) => [ planet.id, planet ] ) );
    const bySite = new Map();
    const records = [];
    function key( planet, site ) {
        if ( !bySite.has( site ) ) bySite.set( site, { planet, site, key: planet.id + '/' + site.code } );
        return bySite.get( site ).key;
    }
    for ( const planet of planets ) {
        for ( const mention of planet.mentions ) {
            const from = key( planet, mention.from );
            const to = key( planet, mention.to );
            records.push( { from, to, planet, mention } );
        }
    }
    // Only use a cross-paper step if the same record names both results.
    // A citation, a shared topic or matching status alone cannot add a step.
    for ( const link of links ) {
        const a = byPaper.get( link.from ),
            b = byPaper.get( link.to );
        if ( !a || !b || a === b ) continue;
        const left = sourceSites( a, link ),
            right = sourceSites( b, link );
        for ( const start of left )
            for ( const end of right )
                records.push( { from: key( a, start ), to: key( b, end ), link, sites: [ start, end ] } );
    }
    const rows = planets.flatMap( ( planet ) =>
        planet.sites.filter( ( site ) => bySite.has( site ) ).map( ( site ) => bySite.get( site ) ),
    );
    const byKey = new Map( rows.map( ( row ) => [ row.key, row ] ) );
    const graph = adjacency( records, () => false );
    const cache = new Map();
    function reach( row ) {
        if ( !cache.has( row ) ) cache.set( row, reachableNodes( graph, row.key ) );
        return cache.get( row );
    }
    const first =
        rows.find( ( row ) => row.site.claim.extractionStatus === 'derived_example' ) ||
        rows.find( ( row ) => row.site.section === 'numerical' ) ||
        rows[ 0 ];
    return { rows, byKey, bySite, records, reach, first, neighbors: graph };
}

// Open a numerical example on another planet when the map has one.
// Otherwise prefer a path with several steps. The reader can pick any end.
export function resultDestinations( index, start ) {
    const seen = index.reach( start );
    const rows = index.rows.filter( ( row ) => row !== start && seen.has( row.key ) );
    const distance = ( row ) => seen.get( row.key ).distance;
    const farthest = rows.slice().sort( ( a, b ) => distance( b ) - distance( a ) );
    const first =
        farthest.find( ( row ) => row.planet !== start.planet && row.site.section === 'numerical' ) ||
        farthest[ 0 ];
    return { rows, first, distance };
}

export function resultPathFor( index, start = index.first, end, option = 1 ) {
    if ( !start || index.bySite.get( start.site ) !== start ) return;
    const destinations = resultDestinations( index, start );
    end ||= destinations.first;
    if ( !destinations.rows.includes( end ) ) return;
    // Give both reading orders the same option numbers. Reversing a path
    // changes neither the author of a passage nor any of its evidence.
    const reverse = start.key > end.key;
    const [ a, b ] = reverse ? [ end, start ] : [ start, end ];
    const seen = index.reach( a );
    const count = seen.get( b.key ).count;
    if ( !Number.isSafeInteger( option ) || option < 1 || option > count ) return;
    const path = selectPath( seen, a.key, b.key, option );
    const nodes = path.ids.map( ( id ) => index.byKey.get( id ) );
    if ( reverse ) {
        nodes.reverse();
        path.legs.reverse();
    }
    const steps = path.legs.map( ( leg, i ) => ( {
        from: nodes[ i ],
        to: nodes[ i + 1 ],
        records: leg.links,
    } ) );
    return { start, end, nodes, steps, destinations, count, option };
}

// When two paths share the current result, show the nearest place they
// differ. Otherwise an observer in orbit could switch paths and see no change.
export function alternateStop( index, path, stop ) {
    if ( !path.nodes[ stop ] || path.count < 2 ) return;
    const next = resultPathFor( index, path.start, path.end, ( path.option % path.count ) + 1 );
    if ( !next ) return;
    let position;
    for ( const [ i, row ] of next.nodes.entries() ) {
        if ( row === path.nodes[ i ] ) continue;
        if ( position === undefined || Math.abs( i - stop ) < Math.abs( position - stop ) ) position = i;
    }
    if ( position !== undefined ) return { path: next, stop: position, row: next.nodes[ position ] };
}

// A measurement always has two specific endpoints. Never substitute a
// sample path if one of the buildings has no recorded connections.
export function resultConnection( atlas, from, to ) {
    const graph = resultGraph( atlas );
    const a = graph.bySite.get( from );
    const b = graph.bySite.get( to );
    if ( a && b ) return resultPathFor( graph, a, b );
}

// The diagram spreads stops out for reading. Orbit keeps the complete
// planet, including every building outside the path, in its usual place.
export function resultOrbitView( path, stop ) {
    const { planet, site } = path.nodes[ stop ];
    const results = path.nodes.filter( ( n ) => n.planet === planet ).map( ( n ) => n.site );
    const pathMentions = path.steps
        .flatMap( ( step ) => step.records )
        .filter( ( row ) => row.planet === planet && row.mention )
        .map( ( row ) => row.mention );
    return {
        level: 'surface',
        planet,
        choice: site,
        pathMentions,
        highlight: { active: true, results },
    };
}
