import { normalizeDoi } from './discovery.js';

const special = {
    '\\': '\\textbackslash{}',
    '{': '\\textbraceleft{}',
    '}': '\\textbraceright{}',
    '~': '\\textasciitilde{}',
    '^': '\\textasciicircum{}',
    '–': '--',
    '—': '---',
    '’': "'",
};

function latex( text ) {
    return String( text )
        .replace( /[\\{}~^–—’&%$#_]/gu, ( char ) => special[ char ] || '\\' + char )
        .normalize( 'NFD' )
        .replace( /([a-z])\u0301/gi, "{\\'$1}" )
        .normalize( 'NFC' );
}

// Comma form keeps compound family names such as Di Nezza together in BibTeX.
function authorName( name ) {
    const full = name.trim();
    if ( full.includes( ',' ) ) return full;
    return full.replace( /^(.+?)\s+((?:(?:Di|de|del|van|von|der|da|la)\s+)*\S+)$/, '$2, $1' );
}

function publication( journal = '' ) {
    const parts = /^(.+?)\s+(\d+)(?:\(([^)]+)\))?,\s*(\w+)(?:\s*[-–—]{1,2}\s*(\w+))?$/u.exec(
        journal,
    );
    if ( !parts ) return { journal };
    const [ , name, volume, number, start, end ] = parts;
    const location = end ? { pages: start + '--' + end } : { eid: start };
    return { journal: name, volume, number, ...location };
}

function keyPart( value ) {
    return value.normalize( 'NFKD' ).replace( /[^a-z0-9]/gi, '' );
}

export function bibliography( papers ) {
    const seen = new Set();
    const keys = new Set();
    const entries = [];
    for ( const paper of papers ) {
        const doi = normalizeDoi( paper.doi );
        const identity = doi || ( paper.id && 'id:' + paper.id );
        if ( identity && seen.has( identity ) ) continue;
        if ( identity ) seen.add( identity );

        const authors = ( paper.authors || [] ).map( authorName );
        const family = keyPart( authors[ 0 ]?.split( ',' )[ 0 ] || '' ) || 'Atlas';
        const suffix = keyPart( paper.id || doi || paper.title || '' );
        const stem = family + ( paper.year || '' ) + ( suffix ? '-' + suffix : '' );
        let key = stem;
        for ( let i = 2; keys.has( key.toLowerCase() ); i++ ) key = stem + '-' + i;
        keys.add( key.toLowerCase() );

        const fields = {
            author: authors.join( ' and ' ),
            title: paper.title,
            ...publication( paper.journal ),
            year: paper.year,
            doi: paper.doi?.trim().toLowerCase() === doi ? paper.doi.trim() : doi,
        };
        const lines = Object.entries( fields )
            .filter( ( [ , value ] ) => value )
            .map( ( [ name, value ] ) => {
                const text = name === 'title' ? '{' + latex( value ) + '}' : latex( value );
                return '    ' + name + ' = {' + text + '}';
            } );
        const type = fields.journal ? 'article' : 'misc';
        entries.push( '@' + type + '{' + key + ',\n' + lines.join( ',\n' ) + '\n}\n' );
    }
    return entries.join( '\n' );
}
