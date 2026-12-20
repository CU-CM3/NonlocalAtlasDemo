import { searchCatalog, searchable } from '../catalog.js';
import { matchesSection } from './atlas.js';

// Building numbers restart on every paper. A bare paper ID takes precedence
// (T2 is also a paper). A leading # always selects a building number.
function address( query, papers ) {
    const value = query.trim().normalize( 'NFKC' ).toLowerCase();
    if ( /@\d+$/.test( value ) ) return { claimId: value };
    const match = value.match( /^([a-z]+\d+)(?:\s*[·\/:–-]\s*|\s+|$)(.*)$/ );
    const paper = match && papers.find( ( p ) => p.id.toLowerCase() === match[ 1 ] );
    const text = paper ? match[ 2 ].trim() : value;
    const code = text.match( /^#?([tn]\d+)$/ )?.[ 1 ].toUpperCase();
    const label = text.replace( /\s+/g, ' ' );
    if (
        /^(theorem|proposition|lemma|corollary|remark|figure|table|example|algorithm) \d+(?:\.\d+)*[a-z]?$/.test(
            label,
        )
    )
        return { paper, label };
    return { paper, text, code };
}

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
    const { paper, text, code, claimId, label } = address( query, papers );
    const candidates = paper ? [ paper ] : papers;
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
            if ( paper && paper.id !== planet.id ) return [];
            const hit = hits.has( planet.id );
            if ( hit && !filter && !paper ) return [ { planet, results: [] } ];
            const results = planet.sites.filter( ( site ) => {
                if ( !matchesSection( site, section ) || ( matchesOnly && !site.match ) ) return false;
                if ( status && site.status !== status ) return false;
                if ( claimId ) return site.claim.id.toLowerCase() === claimId;
                if ( label ) return site.building.names.some( ( item ) => item.toLowerCase() === label );
                if ( code ) return site.code === code;
                return hit || resultMatch( site, terms );
            } );
            if ( !results.length && ( filter || !hit ) ) return [];
            return [ { planet, results, openResult: filter || !hit } ];
        } );
        return rows.length ? [ { system, rows } ] : [];
    } );
}
