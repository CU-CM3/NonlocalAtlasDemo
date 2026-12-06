export const relationTypes = {
    citation: {
        label: 'Citation',
        color: '#4977b9',
        dash: '',
        directed: true,
        description:
            'A → B means A lists B in its references. The arrow points to the cited paper. A proof dependency requires additional evidence.',
    },
    framework: {
        label: 'Framework',
        color: '#ba5362',
        dash: '',
        directed: true,
        description:
            'A → B means A explicitly adopts or extends the framework in B, for example by applying it to new boundary conditions. Select the connection for details.',
    },
    problem: {
        label: 'Shared problem',
        color: '#a18523',
        dash: '6 4',
        directed: false,
        description:
            'The papers address the same question, such as whether nonlocal solutions approach local solutions as the interaction radius shrinks. Models and assumptions can differ. The line has no direction.',
    },
    comparison: {
        label: 'Method comparison',
        color: '#27816f',
        dash: '6 4',
        directed: false,
        description:
            'The papers use different methods for related problems, such as distinct boundary treatments or discretizations. The comparison is undirected and does not imply a citation.',
    },
};

export const importanceLabels = { context: 'Background', close: 'Close', central: 'Central' };
const widths = { context: 1.4, close: 2.5, central: 3.8 };

export function connectionName( { type, from, to } ) {
    switch ( type ) {
        case 'citation':
            return `${from} cites ${to}`;
        case 'framework':
            return `${from} builds on ${to}’s framework`;
        default:
            return `${from} and ${to}`;
    }
}

export function relationWidth( { importance } ) {
    return widths[ importance ] ?? widths.context;
}

function bibliographicConnection( edge ) {
    return {
        id: edge.id,
        from: edge.from,
        to: edge.to,
        type: 'citation',
        importance: 'context',
        basis: 'source_explicit',
        label: 'Bibliographic citation',
        detail: edge.connectionDetail || edge.rationale,
        importanceReason:
            'The bibliography confirms the reference. A specific proof or algorithmic dependency requires additional evidence.',
        edgeIds: [ edge.id ],
        sources: [ { paperId: edge.from, url: edge.source, locator: edge.locator, claimIds: [] } ],
    };
}

export function paperConnections( data ) {
    const citations = data.edges
        .filter( ( edge ) => edge.kind === 'cites' )
        .map( bibliographicConnection );
    return citations.concat( data.relations || [] );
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

export function visibleConnections( connections, primary, enabled, focus = null ) {
    const visible = [];
    for ( const group of groupConnections( connections ).values() ) {
        const { from, to } = group[ 0 ];
        if ( focus && ( focus === from || focus === to ) ) {
            visible.push( ...group );
        } else if ( group.some( ( connection ) => primary.has( connection.id ) ) ) {
            // Choose lanes before filtering so disabling a type cannot promote a substitute.
            const ranked = group.sort(
                ( a, b ) => relationWidth( b ) - relationWidth( a ) || a.id.localeCompare( b.id ),
            );
            visible.push( ...ranked.slice( 0, 2 ) );
        }
    }
    return visible.filter( ( connection ) => enabled.has( connection.type ) );
}
