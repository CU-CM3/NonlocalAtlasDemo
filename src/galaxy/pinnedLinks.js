import { groupConnections, relationTypes } from '../paper-relations.js';
import { nearbyLinks, neighborhood, sourceSites } from './atlas.js';

// An empty selection asks for a point on the map. Resolve a bookmark
// against the current papers before drawing its links.
export function pinnedLinks( atlas, routes, selection ) {
    if ( !Array.isArray( selection ) ) return;
    if ( !selection.length ) return { ids: [] };
    const origin = atlas.planets.get( selection[ 0 ] );
    if ( !origin ) return;
    const other = selection[ 1 ] === origin.id ? undefined : atlas.planets.get( selection[ 1 ] );
    const map = neighborhood( atlas, routes, { planet: origin, direction: 'all' } );
    const byId = new Map( map.rows.map( ( row ) => [ row.planet.id, row ] ) );
    const ids = other ? [ origin.id, other.id ] : [ origin.id ];
    const links = other ? byId.get( other.id )?.links || [] : map.links;
    const peers = new Set( other ? [ other.id ] : byId.keys() );
    const records = links.map( ( link ) => linkSources( atlas, link ) );
    // One theorem can occur in several records. Index only the visible
    // records that explicitly name it, using the paper as part of its key.
    const namedResults = new Map();
    for ( const { link, results } of records ) {
        for ( const result of results ) {
            if ( !namedResults.has( result.key ) )
                namedResults.set( result.key, { ...result, links: new Set() } );
            namedResults.get( result.key ).links.add( link );
        }
    }
    // A hidden record is different from a pair with no direct evidence.
    const connected = new Set();
    const hiddenTypes = new Set();
    let hidden = 0;
    for ( const link of nearbyLinks( atlas, { planet: origin } ) ) {
        const id = link.from === origin.id ? link.to : link.from;
        connected.add( id );
        if ( ( !other || other.id === id ) && !routes.enabled.has( link.type ) ) {
            hidden++;
            hiddenTypes.add( link.type );
        }
    }
    return {
        origin,
        other,
        ids,
        peers,
        connected,
        byId,
        links,
        records,
        namedResults,
        pairs: groupConnections( links ),
        hidden,
        hiddenTypes,
    };
}

// A result belongs to the link that names it. Never borrow the results of a
// comparison for a citation between the same two papers.
export function linkSources( atlas, link ) {
    const ends = [ link.from, link.to ].map( ( id ) => atlas.planets.get( id ) );
    const results = ends.flatMap( ( planet ) =>
        sourceSites( planet, link ).map( ( site ) => ( {
            planet,
            site,
            key: planet.id + '/' + site.code,
        } ) ),
    );
    const locators = ( link.sources || [] )
        .filter( ( source ) => source.locator )
        .map( ( source ) => {
            const named = results.filter(
                ( { planet, site } ) =>
                    planet.id === source.paperId && source.claimIds?.includes( site.claim.id ),
            );
            return {
                label: [ source.paperId, ...named.map( ( row ) => row.site.code ) ].join( ' ' ),
                title: named.map( ( row ) => row.site.textTitle ).join( ' · ' ),
                key: named.length === 1 ? named[ 0 ].key : undefined,
                locator: source.locator,
            };
        } );
    const unresolved = atlas.referenceChecks
        .get( link.id )
        ?.some( ( check ) => check.result === 'unresolved' );
    return { link, results, locators, type: relationTypes[ link.type ], unresolved };
}
