import { breakdown, neighborhood, resultSummary } from './atlas.js';

// The packet stores result versions and can cover more papers than the map.
// Resolve the IDs again in the active map. Never copy statements or ratings
// from an imported file, or replace a missing edition with a newer edition.
function resolve( atlas, saved ) {
    const items = [];
    const byId = new Map();
    for ( const { section, claim } of saved ) {
        const planet = atlas.planets.get( claim.paperId );
        const site = planet?.sites.find( ( s ) => s.section === section && s.claim.id === claim.id );
        if ( !site ) continue;
        if ( !byId.has( planet.id ) ) byId.set( planet.id, { planet, entries: [] } );
        const row = byId.get( planet.id );
        if ( row.entries.some( ( entry ) => entry.site === site ) ) continue;
        const entry = { planet, site, key: planet.id + '/' + site.code };
        row.entries.push( entry );
        items.push( entry );
    }
    for ( const row of byId.values() )
        row.checks = {
            key: 'p-' + row.planet.id,
            ...breakdown( row.entries.map( ( entry ) => entry.site ) ),
        };
    return { items, byId };
}

// Include saved papers with no direct connection. The lines describe paper
// records. A result pair is named only if both IDs occur in one source list.
export function savedView( atlas, routes, { start, end }, saved ) {
    const { items, byId } = resolve( atlas, saved );
    const collection = { items, byId, outside: saved.length - items.length };
    if ( !items.length ) return { level: 'galaxy', collection };

    const sites = items.map( ( entry ) => entry.site );
    const first = items.find( ( entry ) => entry.site === start );
    const origin = first || items[ 0 ];
    const { planet, site } = origin;
    const peers = neighborhood( atlas, routes, { planet, direction: 'all' } );
    const links = new Map( peers.rows.map( ( row ) => [ row.planet.id, row.links ] ) );
    const choices = items.filter( ( entry ) => entry.planet !== planet );
    const source = atlas.network.bySite.get( site );
    const named = new Map( source?.targets.map( ( row ) => [ row.site, row ] ) );
    const partner = choices.find( ( entry ) => entry.site === end );
    const target =
        partner ||
        choices.find( ( entry ) => named.has( entry.site ) ) ||
        choices.find( ( entry ) => links.has( entry.planet.id ) ) ||
        choices[ 0 ];

    const groups = [];
    for ( const system of atlas.systems ) {
        const rows = system.paperIds.flatMap( ( id ) => {
            if ( !byId.has( id ) || id === planet.id ) return [];
            const row = byId.get( id );
            row.links = links.get( id ) || [];
            row.current = row.entries.find( ( entry ) => named.has( entry.site ) ) || row.entries[ 0 ];
            return [ row ];
        } );
        if ( rows.length ) groups.push( { system, rows } );
    }
    const rows = groups.flatMap( ( group ) => group.rows );
    const neighbors = { groups, rows, links: rows.flatMap( ( row ) => row.links ) };
    return {
        level: 'neighbors',
        planet,
        neighbors,
        collection: {
            ...collection,
            ...resultSummary( sites ),
            origin,
            target,
            choices,
            missing: !!( ( start && !first ) || ( end && !partner ) ),
            links: links.get( target?.planet.id ) || [],
            joint: named.get( target?.site )?.links || [],
        },
    };
}
