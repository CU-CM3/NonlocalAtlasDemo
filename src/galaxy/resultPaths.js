import { adjacency, reachableNodes, selectPath } from './paths.js';
import { sourceSites } from './resultLinks.js';

export const mentionStyle = { color: '#ffe7b5', dash: '' };
export const recordKey = ( step, i ) => 'record-' + step + '-' + i;

// A result path is a reading order. Readers can inspect a passage from
// either end. Keep the original record to show who names whom, including
// two separate passages that point in opposite directions.
const graphs = new WeakMap();
export function resultGraph( atlas ) {
    if ( graphs.has( atlas ) ) return graphs.get( atlas );
    const bySite = new Map();
    const records = [];
    function key( planet, site ) {
        if ( !bySite.has( site ) ) bySite.set( site, { planet, site, key: planet.id + '/' + site.code } );
        return bySite.get( site ).key;
    }
    for ( const planet of atlas.mentionPlanets ) {
        for ( const mention of planet.mentions ) {
            const from = key( planet, mention.from );
            const to = key( planet, mention.to );
            records.push( { from, to, planet, mention } );
        }
    }
    // Only use a cross-paper step if the same record names both results.
    // A citation, a shared topic or matching status alone cannot add a step.
    for ( const link of atlas.network.records ) {
        const a = atlas.planets.get( link.from ),
            b = atlas.planets.get( link.to );
        const left = sourceSites( a, link ),
            right = sourceSites( b, link );
        for ( const start of left )
            for ( const end of right )
                records.push( { from: key( a, start ), to: key( b, end ), link, sites: [ start, end ] } );
    }
    const rows = atlas.systems.flatMap( ( s ) =>
        s.planets.flatMap( ( planet ) =>
            planet.sites.filter( ( site ) => bySite.has( site ) ).map( ( site ) => bySite.get( site ) ),
        ),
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
    const index = { rows, byKey, bySite, records, reach, first };
    graphs.set( atlas, index );
    return index;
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
