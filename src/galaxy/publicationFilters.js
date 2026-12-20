import { sharedTopics } from './topics.js';

// A name is an exact entry in the Atlas author list. Never merge initials,
// aliases or names that look alike. The result is a set of papers, not an
// assertion about a person's identity or a new relation between papers.
function authorRows( atlas ) {
    const names = new Map();
    for ( const planet of atlas.planets.values() ) {
        const authors = planet.paper.authors || [];
        const text = authors.join( ', ' );
        let start = 0;
        for ( const name of authors ) {
            const end = start + name.length;
            if ( name.trim() ) {
                if ( !names.has( name ) ) names.set( name, new Map() );
                const rows = names.get( name );
                if ( !rows.has( planet ) ) rows.set( planet, { key: 'author', text, marks: [] } );
                rows.get( planet ).marks.push( { start, end } );
            }
            start = end + 2;
        }
    }
    return names;
}

function selection( kind, id, label, rows ) {
    const matches = new Map();
    const firstYears = new Map();
    let start = Infinity,
        end = -Infinity;
    for ( const [ planet, quote ] of rows ) {
        matches.set( planet.id, quote );
        const year = planet.paper.year;
        start = Math.min( start, year );
        end = Math.max( end, year );
        const prior = firstYears.get( planet.system );
        if ( !prior || prior > year ) firstYears.set( planet.system, year );
    }
    return { kind, id, label, key: kind + '/' + id, matches, firstYears, start, end };
}

function index( atlas ) {
    const authors = [ ...authorRows( atlas ) ]
        .map( ( [ name, rows ] ) => selection( 'author', name, name, rows ) )
        .sort( ( a, b ) => a.label.localeCompare( b.label, 'en' ) );
    const topics = sharedTopics( atlas ).options.map( ( item ) =>
        selection(
            'topic',
            item.id,
            item.label,
            item.rows.map( ( row ) => [ row.planet, row.quotes[ 0 ] ] ),
        ),
    );
    const byKey = new Map( [ ...authors, ...topics ].map( ( item ) => [ item.key, item ] ) );
    return { authors, topics, byKey };
}

// A subgraph has its own publications and its own search terms.
const cache = new WeakMap();
export function publicationFilters( atlas ) {
    if ( !cache.has( atlas ) ) cache.set( atlas, index( atlas ) );
    return cache.get( atlas );
}

// An intersection explains why a pair may be useful to read together.
// It never adds an edge to the graph used by paths and flights.
export function sharedPublications( atlas, from, to ) {
    const { authors, topics } = publicationFilters( atlas );
    const both = ( group ) => group.matches.has( from ) && group.matches.has( to );
    return { authors: authors.filter( both ), topics: topics.filter( both ) };
}
