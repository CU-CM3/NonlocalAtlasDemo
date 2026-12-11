import { normalizeDoi } from './discovery.js';

export function searchable( value ) {
    return value
        .normalize( 'NFKD' )
        .toLowerCase()
        .replace( /\p{M}/gu, '' )
        .replace( /['‘’]/g, '' )
        .replace( /[‐‑–—,;:-]/g, ' ' );
}

export function searchCatalog( papers, query ) {
    const normalized = normalizeDoi( query );
    if ( /^10\.\d{4,9}\/\S+$/.test( normalized ) )
        return papers.filter( ( paper ) => normalizeDoi( paper.doi ) === normalized );
    const words = searchable( normalized ).split( /\s+/ ).filter( Boolean );
    if ( !words.length ) return [];
    return papers.filter( ( paper ) => {
        const fields = [
            paper.title,
            paper.doi,
            paper.year,
            paper.journal,
            ...paper.authors,
            ...paper.keywords,
        ];
        const haystack = searchable( fields.join( ' ' ) );
        return words.every( ( word ) => haystack.includes( word ) );
    } );
}
