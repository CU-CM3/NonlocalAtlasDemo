// These are occurrences in Atlas text. They are independent of the paper
// graph. A passage can mention a theorem to explain why it does not apply.
export const mentionFields = {
    assumptions: 'Assumptions',
    statement: 'Statement',
    scope: 'Scope',
    importance: 'Atlas context',
    reviewNotes: 'Atlas review note',
};

const label = /^(Theorem|Lemma|Proposition|Corollary|Example|Figure|Table) \d+(?:\.\d+)*$/;
const reference =
    /\b(Theorem|Lemma|Proposition|Corollary|Example|Figure|Table)s?\s+(\d+(?:\.\d+)*)\b(?!\.\d)(?:\s+(?:and|or)\s+(\d+(?:\.\d+)*)\b(?!\.\d))?/g;

export function numberOf( claim ) {
    if ( label.test( claim.number ) ) return claim.number;
    // Some contributions keep their original theorem number in the locator.
    // Accept it only when the statement itself opens with that exact label.
    if ( claim.number === 'Contribution' ) {
        const start = claim.statement?.match( /^(Theorem \d+(?:\.\d+)*) (?:states|gives)\b/ );
        const locations = [ ...( claim.locator || '' ).matchAll( reference ) ];
        if ( start && locations.length === 1 && locations[ 0 ][ 0 ] === start[ 1 ] ) return start[ 1 ];
    }
}

function sameSource( a, b ) {
    if ( a.paperId !== b.paperId || !a.sourceUrl || a.sourceUrl !== b.sourceUrl ) return false;
    return (
        a.extractionStatus === 'derived_example' ||
        ( a.sourceVersion && a.sourceVersion === b.sourceVersion )
    );
}

// Do not interpret a general note repeated across several results as a
// reference from each of those results. Keep the complete original passage.
function passages( sites ) {
    const rows = [];
    const shared = new Set();
    const notes = new Set();
    for ( const site of sites ) {
        for ( const key of Object.keys( mentionFields ) ) {
            for ( const text of [ site.claim[ key ] ].flat() ) {
                if ( !text || typeof text !== 'string' ) continue;
                if ( key === 'reviewNotes' ) {
                    if ( notes.has( text ) ) shared.add( text );
                    notes.add( text );
                }
                rows.push( { site, key, text } );
            }
        }
    }
    return rows.filter( ( row ) => row.key !== 'reviewNotes' || !shared.has( row.text ) );
}

export function textMentions( sites ) {
    const labels = new Map();
    for ( const site of sites ) {
        const number = numberOf( site.claim );
        if ( number ) labels.set( number, labels.has( number ) ? null : site );
    }
    const pairs = new Map();
    for ( const { site: from, key, text } of passages( sites ) ) {
        for ( const match of text.matchAll( reference ) ) {
            for ( const value of [ match[ 2 ], match[ 3 ] ].filter( Boolean ) ) {
                const number = match[ 1 ] + ' ' + value;
                const to = labels.get( number );
                if ( !to || to === from || !sameSource( from.claim, to.claim ) ) continue;
                const id = from.code + '/' + to.code;
                if ( !pairs.has( id ) ) pairs.set( id, { id, from, to, number, quotes: [] } );
                const { quotes } = pairs.get( id );
                let quote = quotes.find( ( q ) => q.key === key && q.text === text );
                if ( !quote ) {
                    quote = { key, text, marks: [] };
                    quotes.push( quote );
                }
                // In "Theorem 3.10 or 3.11", emphasize only the selected number.
                const token = match[ 3 ] ? value : match[ 0 ];
                const start = match.index + match[ 0 ].lastIndexOf( token );
                quote.marks.push( { start, end: start + token.length } );
            }
        }
    }
    return [ ...pairs.values() ];
}

export function quoteParts( { text, marks } ) {
    const parts = [];
    let cursor = 0;
    for ( const { start, end } of marks ) {
        if ( start < cursor ) continue;
        if ( cursor < start ) parts.push( { text: text.slice( cursor, start ) } );
        parts.push( { text: text.slice( start, end ), marked: true } );
        cursor = end;
    }
    if ( cursor < text.length ) parts.push( { text: text.slice( cursor ) } );
    return parts;
}

export function mentionsFor( planet, site ) {
    if ( !site ) return planet.mentions;
    return [
        ...planet.mentions.filter( ( row ) => row.from === site ),
        ...planet.mentions.filter( ( row ) => row.to === site ),
    ];
}
