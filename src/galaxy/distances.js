import { geography } from './geography.js';
import { sourceSites } from './resultLinks.js';

// Select an example from the local text. A numerical record that refers
// to a theorem lets the reader see both kinds of building at once.
export function initialBuilding( planet ) {
    const cross = planet.mentions.find(
        ( { from, to } ) => from.section === 'numerical' && to.section === 'theory',
    );
    return cross?.from || planet.mentions[ 0 ]?.from || planet.sites[ 0 ];
}

export function measurement( planet, from = initialBuilding( planet ), to ) {
    const rows = distancesFrom( planet, from );
    const index = to ? rows.findIndex( ( row ) => row.site === to ) : 0;
    const row = rows[ index ];
    if ( row ) return { from, to: row.site, pair: row.pair, rows, index };
}

export function oppositeSection( { from, rows } ) {
    return rows.find( ( row ) => row.site.section !== from.section );
}

// Entering the table directly starts with an experiment and a theory
// result. Changing projections inside the chart keeps the reader's pair.
export function initialComparison( planet, site ) {
    const first = measurement( planet, site );
    const other = first && oppositeSection( first );
    return (
        other && { ...first, to: other.site, pair: other.pair, index: first.rows.indexOf( other ) }
    );
}

export function locationReason( { direct, listed, section, shared } ) {
    if ( direct.length ) return 'Text mention';
    if ( listed ) return 'Shared link';
    if ( section ) return 'Section ' + section;
    if ( shared.length ) return 'Shared words';
    return 'No match';
}

// An inspected building takes priority. Otherwise a filter restricts the
// other end of the measurement. A reader can point to any theory result
// to find the nearest numerical result, including one on the far side.
export function previewDistance( planet, site, origin, matches ) {
    const rows = distancesFrom( planet, site );
    const reference = origin && site !== origin;
    const row = reference
        ? rows.find( ( p ) => p.site === origin )
        : matches
          ? rows.find( ( p ) => matches.includes( p.site ) )
          : rows[ 0 ];
    if ( !row ) return;
    const filtered = !reference && !!matches;
    const { direct, shared } = row.pair;
    let reason = locationReason( row.pair );
    if ( direct.length > 1 ) reason = 'Each mentions the other';
    else if ( direct.length ) reason = direct[ 0 ].from.code + ' mentions ' + direct[ 0 ].to.code;
    else if ( row.pair.listed ) reason = 'Listed in the same link';
    else if ( row.pair.section ) reason = 'Both in ' + reason;
    else if ( shared.length ) reason = 'Both use “' + shared[ 0 ].term + '”';
    else reason = filtered ? 'No shared term' : 'No match found';
    return { ...row, nearest: !reference, filtered, reason };
}

// Put the smaller group across the top. Each cell uses the same pair as
// the globe, including pairs with no shared words or source records.
export function sectionDistances( planet ) {
    const t = planet.sites.filter( ( s ) => s.section === 'theory' );
    const n = planet.sites.filter( ( s ) => s.section === 'numerical' );
    if ( !t.length || !n.length ) return;
    const [ across, down ] = t.length < n.length ? [ t, n ] : [ n, t ];
    const cells = new Map( down.map( ( s ) => [ s, new Map() ] ) );
    for ( const pair of geography( planet ).pairs ) {
        const { a, b } = pair;
        if ( a.section === b.section ) continue;
        if ( cells.has( a ) ) cells.get( a ).set( b, pair );
        else cells.get( b ).set( a, pair );
    }
    const rows = down.map( ( site ) => ( {
        site,
        pairs: across.map( ( column ) => cells.get( site ).get( column ) ),
    } ) );
    return { columns: across, rows };
}

// Azimuthal equidistant projection about a given building. The radial
// distance is the true angular separation, including on the far side.
// There is no single bearing at the antipode. Map it to the north rim.
export function distancesFrom( planet, site ) {
    if ( !site || planet.sites.length < 2 ) return [];
    const { pairs, normals } = geography( planet );
    const index = planet.sites.indexOf( site );
    if ( index < 0 ) return [];
    const [ x, y, z ] = normals[ index ];
    const h = Math.hypot( x, z );
    const east = h ? [ z / h, -x / h ] : [ 1, 0 ];
    const rows = [];
    for ( const pair of pairs ) {
        if ( pair.i !== index && pair.j !== index ) continue;
        const j = pair.i === index ? pair.j : pair.i;
        const [ a, b, c ] = normals[ j ];
        const along = a * east[ 0 ] + c * east[ 1 ];
        const up = b * h + y * ( a * east[ 1 ] - c * east[ 0 ] );
        const range = pair.angle / 180;
        const d = Math.hypot( along, up );
        rows.push( {
            site: planet.sites[ j ],
            pair,
            x: d > 1e-9 ? ( range * along ) / d : 0,
            y: d > 1e-9 ? ( -range * up ) / d : -range,
        } );
    }
    return rows.sort( ( a, b ) => a.pair.angle - b.pair.angle );
}

// The chart and its downloadable records must agree, even if the
// selection omits some of the papers that affected the placement.
export function jointSources( planet, pair, links ) {
    if ( !pair.listed ) return [];
    return links.filter( ( link ) => {
        const group = sourceSites( planet, link );
        return group.includes( pair.a ) && group.includes( pair.b );
    } );
}

export function sharedPassages( pair, item ) {
    return [ 'a', 'b' ].map( ( end ) => {
        const { field, index, start, end: stop } = item[ end ];
        const value = pair[ end ].claim[ field ];
        const text = index == null ? value : value[ index ];
        return { code: pair[ end ].code, field, index, text, marks: [ { start, end: stop } ] };
    } );
}
