import { pairKey, relationTypes } from '../paper-relations.js';
import { lanes, nearbyLinks, systemFlows, types } from './atlas.js';

// Count the papers and buildings that exist at the selected publication date.
// The links have already passed the date and type filters. A system can have
// internal links and links to other systems, and each record counts only once.
export function surveyBody( { planet, system, members }, routes, timeline ) {
    const planets = planet
        ? [ planet ]
        : system.planets.filter( ( p ) =>
              members ? members.includes( p ) : !timeline || timeline.visible.has( p.id ),
          );
    const sites = planets.flatMap( ( p ) => p.sites );
    const theory = sites.filter( ( site ) => site.section === 'theory' );
    const theorems = theory.filter( ( site ) => site.building.shape === 'tower' ).length;
    const links = nearbyLinks( routes, { system, planet } );
    const peers = new Set();
    const corridors =
        system &&
        new Set(
            routes.bundles
                .filter( ( row ) => row.first === system || row.second === system )
                .map( ( row ) => row.key ),
        );
    let internal = 0;
    for ( const { from, to } of links ) {
        if ( planet ) peers.add( from === planet.id ? to : from );
        else if ( system.paperIds.includes( from ) && system.paperIds.includes( to ) ) internal++;
    }
    return {
        planets: planets.length,
        firstYear: planets[ 0 ]?.paper.year,
        lastYear: planets.at( -1 )?.paper.year,
        theorems,
        other: theory.length - theorems,
        numerical: sites.length - theory.length,
        links: links.length,
        internal,
        peers: planet && peers,
        rows: planet && linkRows( links, { paperIds: [ planet.id ] } ),
        corridors,
    };
}

// Count each type in both directions relative to the paper or system on the card.
function linkRows( links, first ) {
    const rows = [];
    for ( const type of types ) {
        const members = links.filter( ( link ) => link.type === type );
        if ( !members.length ) continue;
        rows.push( {
            type,
            ...relationTypes[ type ],
            ...lanes[ type ],
            ...systemFlows( members, first ),
        } );
    }
    return rows;
}

export function surveyBundle( { first, links } ) {
    return { pairs: new Set( links.map( pairKey ) ).size, rows: linkRows( links, first ) };
}
