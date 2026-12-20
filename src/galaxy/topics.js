// Reuse the Atlas keywords. These shorter search terms also occur across
// areas, for example "interface" in both coupling and phase change models.
// A phrase selects papers. Only the original records can connect them.
const phrases = [
    'Boundary',
    'Coupling',
    'Diffusion',
    'Fractional',
    'Interface',
    'Interaction radius',
    'Kernel',
    'Local limit',
    'Mesh',
    'Neumann',
    'Stability',
    'Volume',
];

export const topicFields = {
    question: 'Reading question',
    title: 'Paper title',
    summary: 'Atlas summary',
    keyword: 'Atlas keyword',
};

function words( text ) {
    // Keep offsets in the original UTF-16 text for the highlighted excerpt.
    // Never highlight a command or split a formula into two pieces.
    const parts = [];
    for ( const m of text.matchAll( /\\\([\s\S]*?\\\)|[\p{L}\p{M}\p{N}]+/gu ) ) {
        const word = m[ 0 ];
        if ( !word.startsWith( '\\' ) )
            parts.push( {
                key: word.normalize( 'NFC' ).toLowerCase(),
                start: m.index,
                end: m.index + word.length,
            } );
    }
    return parts;
}

function entries( { demoQuestion, title, summary, keywords } ) {
    const list = [
        [ 'question', demoQuestion ],
        [ 'title', title ],
        [ 'summary', summary ],
        ...( keywords || [] ).map( ( text ) => [ 'keyword', text ] ),
    ];
    return list.filter( ( [ , text ] ) => typeof text === 'string' && text.trim() );
}

function matches( paper, candidates ) {
    const found = new Map();
    for ( const [ key, text ] of entries( paper ) ) {
        const parts = words( text );
        for ( const [ i, first ] of parts.entries() ) {
            for ( const term of candidates.get( first.key ) || [] ) {
                if ( !term.words.every( ( word, j ) => parts[ i + j ]?.key === word ) ) continue;
                const end = parts[ i + term.words.length - 1 ].end;
                // A space and a hyphen are equivalent. Do not join sentences.
                if ( !/^[\p{L}\p{M}\p{N}\s\u2010-\u2015-]+$/u.test( text.slice( first.start, end ) ) )
                    continue;
                if ( !found.has( term ) ) found.set( term, [] );
                const quotes = found.get( term );
                let quote = quotes.find( ( q ) => q.key === key && q.text === text );
                if ( !quote ) {
                    quote = { key, text, marks: [] };
                    quotes.push( quote );
                }
                quote.marks.push( { start: first.start, end } );
            }
        }
    }
    return found;
}

function index( atlas ) {
    const terms = new Map();
    const candidates = new Map();
    const keywords =
        atlas.topicKeywords || [ ...atlas.planets.values() ].flatMap( ( p ) => p.paper.keywords || [] );
    for ( const label of [ ...phrases, ...keywords ] ) {
        const tokens = words( label ).map( ( part ) => part.key );
        const id = tokens.join( '-' );
        if ( !id || terms.has( id ) ) continue;
        const term = { id, label, words: tokens, rows: [], groups: [] };
        terms.set( id, term );
        const first = tokens[ 0 ];
        if ( !candidates.has( first ) ) candidates.set( first, [] );
        candidates.get( first ).push( term );
    }
    // Keep the panels, the colored arcs and the paper order in agreement.
    for ( const system of atlas.systems ) {
        for ( const planet of system.planets ) {
            for ( const [ term, quotes ] of matches( planet.paper, candidates ) ) {
                const row = { planet, quotes };
                if ( term.groups.at( -1 )?.system !== system ) term.groups.push( { system, rows: [] } );
                term.groups.at( -1 ).rows.push( row );
                term.rows.push( row );
            }
        }
    }
    const options = [ ...terms.values() ].filter( ( term ) => term.rows.length > 1 );
    const byPlanet = new Map();
    for ( const item of options ) {
        const members = new Set( item.rows.map( ( row ) => row.planet.id ) );
        item.links = atlas.links.filter( ( link ) => members.has( link.from ) && members.has( link.to ) );
        for ( const id of members ) {
            if ( !byPlanet.has( id ) ) byPlanet.set( id, [] );
            byPlanet.get( id ).push( item );
        }
    }
    options.sort( ( a, b ) => a.label.localeCompare( b.label, 'en' ) );
    const first = options.find( ( term ) => term.id === 'local-limit' ) || options[ 0 ];
    return { options, byPlanet, first };
}

// The map changes when the paper selection changes. Avoid rescanning
// every title and question while the user changes the selected topic.
const topics = new WeakMap();
export function sharedTopics( atlas ) {
    if ( !topics.has( atlas ) ) topics.set( atlas, index( atlas ) );
    return topics.get( atlas );
}
