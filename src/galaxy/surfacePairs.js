// Compare records from a single paper. Keep the exact words and offsets
// that account for a placement. A match creates no evidence or graph link.
const prose = new Set(
    (
        'a an and also are as at be been both but by can case cases compared contains could ' +
        'different does each either example even exists following for form from ' +
        'given gives has have here how if implies include includes into its ' +
        'let like may more must only other ' +
        'over paper result results same set show shows some ' +
        'states such take than that the their then there these they this ' +
        'those through under using use used uses was where when which while ' +
        'will with without yields across all another any author authors between contribution contributions ' +
        'describes each every extends gave give higher lemma not reported satisfy satisfies several ' +
        'specific standard study survey theorem through various very explains why use uses consider ' +
        'against assuming assume according require requires analyze associated allows hold holds take make'
    ).split( ' ' ),
);

// These words can matter in phrases such as “second order” or
// “Neumann data”. A single occurrence is too general.
const broad = new Set(
    (
        'data first function functions method methods model models nonlocal numerical one problem ' +
        'problems second solution solutions state three two unique'
    ).split( ' ' ),
);

function terms( { title, statement, assumptions, importance } ) {
    const terms = new Map();
    const fields = [
        [ 'title', title, 1.4 ],
        [ 'statement', statement, 1 ],
        ...[ assumptions ].flat().map( ( text, index ) => [ 'assumptions', text, 0.73, index ] ),
        [ 'importance', importance, 0.6 ],
    ];
    for ( const [ field, text, weight, index ] of fields ) {
        if ( typeof text !== 'string' ) continue;
        let previous;
        for ( const m of text.matchAll(
            /\$\$[\s\S]*?\$\$|\$[^$]*\$|\\[A-Za-z]+|\\\([\s\S]*?\\\)|\\\[[\s\S]*?\\\]|[\p{L}\p{M}\p{N}]+/gu,
        ) ) {
            const word = m[ 0 ].normalize( 'NFC' ).toLowerCase();
            if (
                word.length < 3 ||
                word.startsWith( '$' ) ||
                word.includes( '\\' ) ||
                prose.has( word ) ||
                /\d/.test( word )
            ) {
                previous = undefined;
                continue;
            }
            const start = m.index,
                end = m.index + m[ 0 ].length;
            const useful = !broad.has( word );
            if ( useful && !terms.has( word ) ) terms.set( word, { field, index, start, end, weight } );
            if (
                previous &&
                ( useful || previous.useful ) &&
                /^[\s\u2010-\u2015-]+$/u.test( text.slice( previous.end, start ) )
            ) {
                const key = previous.word + ' ' + word;
                if ( !terms.has( key ) )
                    terms.set( key, { field, index, start: previous.start, end, weight } );
            }
            previous = { word, start, end, useful };
        }
    }
    return terms;
}

function commonWords( first, second, frequency, count ) {
    const candidates = [];
    for ( const [ term, a ] of first ) {
        const b = second.get( term );
        if ( !b ) continue;
        const words = term.split( ' ' );
        if ( words.length === 1 && a.field !== 'title' && b.field !== 'title' ) continue;
        if ( a.weight < 1 && b.weight < 1 ) continue;
        const value =
            ( 0.45 + Math.log( ( count + 1 ) / ( frequency.get( term ) + 1 ) ) ) *
            ( words.length > 1 ? 2.45 : 1 ) *
            a.weight *
            b.weight;
        candidates.push( { term, words, a, b, value } );
    }
    // Give a phrase one vote. A nested word or another occurrence in
    // the same paragraph does not increase its weight.
    const used = new Set(),
        shared = [];
    for ( const item of candidates.sort( ( a, b ) => b.value - a.value ) ) {
        if ( item.words.some( ( word ) => used.has( word ) ) ) continue;
        for ( const word of item.words ) used.add( word );
        shared.push( item );
        if ( shared.length === 3 ) break;
    }
    return shared;
}

// Require the same version of the same source for section numbers.
// A repeated page, year, theorem prefix or version is insufficient.
function sections( claim ) {
    const values = new Set();
    for ( const m of ( claim.locator || '' ).matchAll( /(?:§+|\bSections?)\s*(\d+(?:\.\d+)*)\b/gi ) )
        values.add( m[ 1 ] );
    return values;
}

function sharedSection( a, b ) {
    if (
        !a.sourceVersion ||
        a.sourceVersion !== b.sourceVersion ||
        !a.sourceUrl ||
        a.sourceUrl !== b.sourceUrl
    )
        return;
    const right = sections( b );
    return [ ...sections( a ) ].find( ( key ) => right.has( key ) );
}

export function surfacePairs( planet ) {
    const { sites, mentions = [], sourceGroups = [] } = planet;
    const vocabulary = sites.map( ( s ) => terms( s.claim ) );
    const frequency = new Map();
    for ( const words of vocabulary )
        for ( const term of words.keys() ) frequency.set( term, ( frequency.get( term ) || 0 ) + 1 );
    const pairs = [];
    for ( const [ i, a ] of sites.entries() ) {
        for ( let j = i + 1; j < sites.length; j++ ) {
            const b = sites[ j ];
            const direct = mentions.filter(
                ( m ) => ( m.from === a && m.to === b ) || ( m.from === b && m.to === a ),
            );
            const listed = sourceGroups.some(
                ( group ) => group.includes( a.claim.id ) && group.includes( b.claim.id ),
            );
            const section = sharedSection( a.claim, b.claim );
            const shared = commonWords( vocabulary[ i ], vocabulary[ j ], frequency, sites.length );
            const total = shared.reduce( ( sum, row ) => sum + row.value, 0 );
            const words = 1 - Math.exp( -0.31 * total );
            const pull = direct.length
                ? 1
                : listed
                  ? 0.64
                  : ( section ? 0.21 : 0 ) + 0.34 * words ** 2;
            pairs.push( { i, j, a, b, direct, listed, section, shared, pull } );
        }
    }
    return pairs;
}
