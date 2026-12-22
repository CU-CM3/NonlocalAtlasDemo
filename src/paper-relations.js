export const relationTypes = {
    citation: {
        label: 'Citation',
        color: '#4977b9',
        directed: true,
        description:
            'A → B means A lists B in its references. The arrow points to the cited paper. A proof dependency requires additional evidence.',
    },
    framework: {
        label: 'Framework',
        color: '#ba5362',
        directed: true,
        description:
            'A → B means A explicitly adopts or extends the framework in B. Select the connection for details.',
    },
    problem: {
        label: 'Shared problem',
        color: '#a18523',
        directed: false,
        description:
            'The papers address the same question. Models and assumptions can differ. The line has no direction.',
    },
    comparison: {
        label: 'Method comparison',
        color: '#27816f',
        directed: false,
        description:
            'The papers use different methods for related problems. The comparison is undirected and does not imply a citation.',
    },
};

// Scores start at 1. The keys identify ratings from older atlas records.
export const importanceLevels = [
    { key: 'context', label: 'Background', width: 1.4 },
    { key: 'close', label: 'Close', width: 2.5 },
    { key: 'central', label: 'Central', width: 6 },
];

export function importanceScore( connection ) {
    return (
        connection.importanceScore ??
        Math.max( 1, 1 + importanceLevels.findIndex( ( level ) => level.key === connection.importance ) )
    );
}

export function importanceText( connection ) {
    const score = importanceScore( connection );
    return `Importance ${score} of ${importanceLevels.length} (${importanceLevels[ score - 1 ].label})`;
}

// The original reading notes also refer to three works outside this map.
const externalTopics = {
    C1: 'Volume constraints',
    N1: 'Approximation comparison',
    S07: 'Meshfree quadrature',
};

// Keep record keys in the source and use topic names in reading text.
export function paperText( text, papers ) {
    return text?.replace(
        /\b(?!H\d+\)|L1 (?:scheme|finite element|time)\b)([A-Z]\d+)\b(?! (?:functions?|elements?|spaces?|hypotheses)\b)( \([^)]+\))?/g,
        ( match, id, extra = '' ) => {
            const paper = papers.get( id );
            if ( !paper ) return externalTopics[ id ] ? externalTopics[ id ] + extra : match;
            if ( extra === ' (' + paper.shortTitle + ')' ) return paper.shortTitle;
            return ( paper.mapLabel || paper.shortTitle ) + extra;
        },
    );
}

export function relationDirection( link, paperId ) {
    const outgoing = link.from === paperId;
    if ( link.type === 'citation' ) return outgoing ? 'Cites' : 'Cited by';
    if ( link.type === 'framework' )
        return outgoing ? 'Uses the framework of' : 'Provides a framework for';
    return relationTypes[ link.type ].label;
}

export function connectionName( connection, papers ) {
    const name = ( id ) => {
        const paper = papers.get( id );
        return paper.mapLabel || paper.shortTitle;
    };
    const from = name( connection.from );
    const to = name( connection.to );
    switch ( connection.type ) {
        case 'citation':
            return `${from} cites ${to}`;
        case 'framework':
            return `${from} builds on ${to}’s framework`;
        default:
            return `${from} and ${to}`;
    }
}

export function relationWidth( connection ) {
    return importanceLevels[ importanceScore( connection ) - 1 ].width;
}

function bibliographicConnection( edge ) {
    return {
        id: edge.id,
        from: edge.from,
        to: edge.to,
        type: 'citation',
        importanceScore: importanceScore( edge ),
        basis: 'source_explicit',
        label: 'Bibliographic citation',
        detail: edge.connectionDetail || edge.rationale,
        importanceReason:
            'A citation alone does not show that a proof or algorithm depends on the cited work or that an error carries over.',
        edgeIds: [ edge.id ],
        sources: [ { paperId: edge.from, url: edge.source, locator: edge.locator, claimIds: [] } ],
    };
}

export function paperConnections( data ) {
    const citations = data.edges
        .filter( ( edge ) => edge.kind === 'cites' )
        .map( bibliographicConnection );
    const relations = ( data.relations || [] ).map( ( relation ) => ( {
        ...relation,
        importanceScore: importanceScore( relation ),
    } ) );
    return citations.concat( relations );
}

export function pairKey( { from, to } ) {
    return [ from, to ].sort().join( '|' );
}

export function groupConnections( connections ) {
    const pairs = new Map();
    for ( const connection of connections ) {
        const key = pairKey( connection );
        if ( !pairs.has( key ) ) pairs.set( key, [] );
        pairs.get( key ).push( connection );
    }
    return pairs;
}

// Source IDs include the version. A general citation has no result IDs.
export function namedResults( link, paperId, rows = [] ) {
    const ids = new Set(
        link.sources
            ?.filter( ( source ) => source.paperId === paperId )
            .flatMap( ( source ) => source.claimIds || [] ),
    );
    return rows.filter( ( row ) => ids.has( row.claim.id ) );
}

// Membership in the same source record is symmetric, even if the paper
// link has a direction. Never join evidence from two different records.
export function resultConnections( links, rowsFor ) {
    const records = [];
    const byResult = new Map();
    function add( link, from, to ) {
        for ( const row of from ) {
            if ( !byResult.has( row ) ) byResult.set( row, { links: [], targets: new Map() } );
            const item = byResult.get( row );
            item.links.push( link );
            for ( const other of to ) {
                if ( !item.targets.has( other ) ) item.targets.set( other, [] );
                item.targets.get( other ).push( link );
            }
        }
    }
    for ( const link of links ) {
        if ( link.from === link.to || !link.sources?.some( ( source ) => source.claimIds?.length ) )
            continue;
        const a = namedResults( link, link.from, rowsFor( link.from ) );
        const b = namedResults( link, link.to, rowsFor( link.to ) );
        if ( !a.length || !b.length ) continue;
        records.push( link );
        add( link, a, b );
        add( link, b, a );
    }
    return { records, byResult };
}

export function visibleConnections( connections, primary, enabled, focus = null ) {
    const visible = [];
    for ( const group of groupConnections( connections ).values() ) {
        const { from, to } = group[ 0 ];
        if ( focus && ( focus === from || focus === to ) ) {
            visible.push( ...group );
        } else if ( group.some( ( connection ) => primary.has( connection.id ) ) ) {
            // Choose lanes before filtering so disabling a type cannot promote a substitute.
            const ranked = group.sort(
                ( a, b ) => importanceScore( b ) - importanceScore( a ) || a.id.localeCompare( b.id ),
            );
            visible.push( ...ranked.slice( 0, 2 ) );
        }
    }
    return visible.filter( ( connection ) => enabled.has( connection.type ) );
}
