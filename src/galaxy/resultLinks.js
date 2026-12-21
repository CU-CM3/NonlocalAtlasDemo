import {
    importanceScore,
    namedResults,
    relationTypes,
    resultConnections,
} from '../paper-relations.js';

// Keep parallel records in the same order in orbit and in the reader.
export const types = Object.keys( relationTypes );
export const compareLinks = ( a, b ) =>
    importanceScore( b ) - importanceScore( a ) ||
    types.indexOf( a.type ) - types.indexOf( b.type ) ||
    a.id.localeCompare( b.id );
export const comparePlanets = ( a, b ) => a.paper.year - b.paper.year || a.id.localeCompare( b.id );

export function sourceSites( planet, link ) {
    return namedResults( link, planet.id, planet.sites );
}

// Report only co-occurrence in the same record. Two separate records cannot
// establish that a source mentions both results. Keep the reader's column order.
export function comparisonEvidence( links, ends ) {
    return links.map( ( link ) => {
        const [ left, right ] = ends.map( ( end ) => sourceSites( end.planet, link ) );
        const pairs = left.flatMap( ( a ) => right.map( ( b ) => [ a, b ] ) );
        const selected = pairs.some( ( pair ) => pair.every( ( site, i ) => ends[ i ].current === site ) );
        return { link, pairs, selected };
    } );
}

export function resultLinks( planets, links ) {
    const { byResult, records } = resultConnections( links, ( id ) => planets.get( id )?.sites );
    const bySite = new Map();
    function entry( site, records ) {
        const planet = planets.get( site.claim.paperId );
        return { planet, site, key: planet.id + '/' + site.code, links: records };
    }
    for ( const [ site, item ] of byResult ) {
        const targets = Array.from( item.targets, ( [ other, sources ] ) => entry( other, sources ) );
        bySite.set( site, { ...entry( site, item.links ), targets } );
    }
    // Keep all results from one paper together in the reader's original order.
    const order = ( a, b ) =>
        a.planet.id.localeCompare( b.planet.id ) ||
        a.planet.sites.indexOf( a.site ) - b.planet.sites.indexOf( b.site );
    const rows = [ ...bySite.values() ].sort( order );
    for ( const row of rows ) {
        row.targets.sort( order );
        row.groups = [];
        for ( const target of row.targets ) {
            if ( row.groups.at( -1 )?.planet !== target.planet )
                row.groups.push( { planet: target.planet, targets: [] } );
            row.groups.at( -1 ).targets.push( target );
        }
    }
    return { rows, bySite, records };
}

// For a first visit, show a result with the most records. This order is
// independent of verification status and does not rate the papers.
export function startingResult( rows ) {
    return [ ...rows ].sort(
        ( a, b ) => b.links.length - a.links.length || b.targets.length - a.targets.length,
    )[ 0 ];
}

// Both the guide and the three-map comparison start with a pair
// of results that the same source records explicitly name.
export function startingPartner( origin ) {
    if ( !origin ) return;
    return [ ...origin.targets ].sort(
        ( a, b ) =>
            b.links.length - a.links.length ||
            Number( b.planet.system === origin.planet.system ) -
                Number( a.planet.system === origin.planet.system ),
    )[ 0 ];
}
