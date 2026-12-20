// A → X ← B and A ← X → B are different questions. Neither pattern is
// a directed path from A to B. Keep the two source records with each X.
export function sharedCitations( atlas, from, to ) {
    const references = new Map();
    const citing = new Map();
    const sides = [ from, to ];
    for ( const link of atlas.links ) {
        if ( link.type !== 'citation' ) continue;
        const outgoing = sides.includes( link.from );
        if ( outgoing === sides.includes( link.to ) ) continue;
        const id = outgoing ? link.to : link.from;
        const rows = outgoing ? references : citing;
        if ( !rows.has( id ) ) rows.set( id, { planet: atlas.planets.get( id ), pairs: [ [], [] ] } );
        const side = sides.indexOf( outgoing ? link.from : link.to );
        rows.get( id ).pairs[ side ].push( link );
    }
    const common = ( rows ) =>
        [ ...rows.values() ]
            .filter( ( row ) => row.pairs.every( ( pair ) => pair.length ) )
            .sort(
                ( a, b ) =>
                    a.planet.paper.year - b.planet.paper.year ||
                    a.planet.id.localeCompare( b.planet.id ),
            );
    return { references: common( references ), citing: common( citing ) };
}

export function citationSelection( atlas, from, to, mode, third ) {
    if ( from === to || !atlas.planets.has( from ) || !atlas.planets.has( to ) ) return;
    const groups = sharedCitations( atlas, from, to );
    mode ??= groups.references.length || !groups.citing.length ? 'references' : 'citing';
    if ( !Object.hasOwn( groups, mode ) ) return;
    const rows = groups[ mode ];
    const index = third === undefined ? 0 : rows.findIndex( ( row ) => row.planet.id === third );
    if ( index < 0 ) return;
    const current = rows[ index ];
    const spokes = current
        ? [ from, to ].map( ( id, i ) => ( { planet: atlas.planets.get( id ), links: current.pairs[ i ] } ) )
        : [];
    return { groups, mode, rows, index, current, spokes };
}
