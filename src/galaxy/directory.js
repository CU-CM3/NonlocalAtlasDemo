import { matchesAddress, resultAddress, searchCatalog, searchable } from '../catalog.js';
import { matchesSection } from './atlas.js';

function resultMatch( site, terms ) {
    const { number, title, id } = site.claim;
    const name = searchable( [ number, site.building.label, title, id ].join( ' ' ) );
    // A search for Theorem 3.1 must exclude Theorem 3.10.
    return terms.every( ( term ) =>
        /^\d+(?:\.\d+)*$/.test( term )
            ? name.match( /\d+(?:\.\d+)*/g )?.includes( term )
            : name.includes( term ),
    );
}

export function searchGalaxy( atlas, { query = '', section = '', status = '', matchesOnly } ) {
    const papers = [ ...atlas.planets.values() ].map( ( planet ) => ( {
        ...planet.paper,
        keywords: [
            planet.id,
            planet.name,
            planet.system,
            planet.paper.shortTitle,
            ...( planet.paper.keywords || [] ),
        ],
    } ) );
    const address = resultAddress( query, ( id ) =>
        atlas.catalogIds.find( ( key ) => key.toLowerCase() === id ),
    );
    const { paperId, text, code, claimId, label } = address;
    const candidates = paperId ? papers.filter( ( p ) => p.id === paperId ) : papers;
    const hits = new Set(
        ( code || claimId || label ? [] : text ? searchCatalog( candidates, text ) : candidates ).map(
            ( p ) => p.id,
        ),
    );
    const terms = searchable( text || '' )
        .split( /\s+/ )
        .filter( Boolean );
    const filter = !!( status || section || matchesOnly );
    return atlas.systems.flatMap( ( system ) => {
        const rows = system.planets.flatMap( ( planet ) => {
            if ( paperId && paperId !== planet.id ) return [];
            const hit = hits.has( planet.id );
            if ( hit && !filter && !paperId ) return [ { planet, results: [] } ];
            const results = planet.sites.filter( ( site ) => {
                if ( !matchesSection( site, section ) || ( matchesOnly && !site.match ) ) return false;
                if ( status && site.status !== status ) return false;
                if ( claimId || label || code ) return matchesAddress( site, address );
                return hit || resultMatch( site, terms );
            } );
            if ( !results.length && ( filter || !hit ) ) return [];
            return [ { planet, results, openResult: filter || !hit } ];
        } );
        return rows.length ? [ { system, rows } ] : [];
    } );
}
