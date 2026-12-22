import { normalizeDoi } from './discovery.js';

// Resolve IDs against the full catalog before applying any map filters.
// T2 still names paper T2 when it is off the map. #T2 selects a result code.
export function resultAddress( query, paperIdFor ) {
    const value = query.trim().normalize( 'NFKC' ).toLowerCase();
    if ( /@\d+$/.test( value ) ) return { claimId: value };
    const match = value.match( /^([a-z]+\d+)(?:\s*[·./:–-]\s*|\s+|$)(.*)$/ );
    const paperId = match && paperIdFor( match[ 1 ] );
    const text = paperId ? match[ 2 ].trim() : value;
    const code = text.match( /^#?([tn]\d+)$/ )?.[ 1 ].toUpperCase();
    const label = text.replace( /\s+/g, ' ' );
    if (
        /^(theorem|proposition|lemma|corollary|remark|figure|table|example|algorithm) (?:[a-z]\.)?\d+(?:\.\d+)*[a-z]?$/.test(
            label,
        )
    )
        return { paperId, label };
    return { paperId, text, code };
}

export function matchesAddress( row, { paperId, code, claimId, label } ) {
    if ( paperId && row.claim.paperId !== paperId ) return false;
    if ( claimId ) return row.claim.id.toLowerCase() === claimId;
    if ( code ) return row.code === code;
    if ( label ) return row.numbering.names.some( ( name ) => name.toLowerCase() === label );
    return true;
}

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
