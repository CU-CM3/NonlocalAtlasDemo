import { confidenceLabels } from './contributions.js';
import { paperGroupName } from './paper-groups.js';
import { resultKey } from './search-location.js';

// The same two results can name each other in different passages. Show
// one neighbor, retain both directions and let the reader inspect both.
export function mentionPartners( row, catalog ) {
    const partners = new Map();
    if ( !row?.mentions ) return partners;
    const selected = resultKey( row );
    for ( const { from, to } of row.mentions ) {
        const key = from === selected ? to : from;
        const other = catalog.get( key );
        if ( !other ) continue;
        const label = partners.has( key )
            ? row.code + ' and ' + other.code + ' mention each other'
            : catalog.get( from ).code + ' mentions ' + catalog.get( to ).code;
        partners.set( key, { key, other, label } );
    }
    return partners;
}

// Filtering removes cells without changing the code or order of a result.
export function matrixLayout( matches, tones ) {
    const areas = new Map( [ ...tones.keys() ].map( ( name ) => [ name, [] ] ) );
    const byPaper = new Map();
    const cells = new Map();
    const counts = { theory: 0, numerical: 0 };
    const statuses = new Map();
    for ( const row of matches ) {
        const { paper, section, status } = row;
        if ( !byPaper.has( paper.id ) ) {
            const line = { paper, theory: [], numerical: [], results: [] };
            byPaper.set( paper.id, line );
            areas.get( paperGroupName( paper ) ).push( line );
        }
        const line = byPaper.get( paper.id );
        line[ section ].push( row );
        line.results.push( row );
        cells.set( resultKey( row ), row );
        counts[ section ]++;
        statuses.set( status, ( statuses.get( status ) || 0 ) + 1 );
    }
    const groups = [ ...areas ].filter( ( [ , lines ] ) => lines.length );
    const lines = groups.flatMap( ( [ , rows ] ) => rows );
    const levels = Object.keys( confidenceLabels ).filter( ( status ) => statuses.has( status ) );
    return { groups, lines, cells, counts, statuses, levels };
}

export function adjacentResult( lines, row, key, entire = false ) {
    const i = lines.findIndex( ( line ) => line.paper.id === row.paper.id );
    if ( i < 0 ) return;
    const line = lines[ i ];
    const offset = line.results.indexOf( row );
    if ( key === 'Home' ) return ( entire ? lines[ 0 ] : line ).results[ 0 ];
    if ( key === 'End' ) return ( entire ? lines.at( -1 ) : line ).results.at( -1 );
    if ( key === 'ArrowLeft' ) return line.results[ offset - 1 ] || lines[ i - 1 ]?.results.at( -1 );
    if ( key === 'ArrowRight' ) return line.results[ offset + 1 ] || lines[ i + 1 ]?.results[ 0 ];
    if ( key !== 'ArrowUp' && key !== 'ArrowDown' ) return;
    const next = lines[ i + ( key === 'ArrowUp' ? -1 : 1 ) ];
    if ( !next ) return;
    const section = next[ row.section ];
    return (
        section.find( ( candidate ) => candidate.code === row.code ) ||
        section[ Math.min( section.length - 1, line[ row.section ].indexOf( row ) ) ] ||
        next.results[ 0 ]
    );
}
