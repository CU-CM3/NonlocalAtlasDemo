function connection( previous, next, records ) {
    return {
        previous,
        next,
        active: previous.active && next.active,
        forward: records.some( ( link ) => link.mention && link.from === previous.row.key ),
        reverse: records.some( ( link ) => link.mention && link.from === next.row.key ),
        records,
    };
}

// Each column is one more step from the start.
export function pathLayers( graph, path, all ) {
    const { start, end, nodes } = path;
    const fromStart = graph.reach( start );
    const fromEnd = graph.reach( end );
    const layers = [];
    const arcs = [];
    const byKey = new Map();
    const selected = new Set( nodes );
    for ( const [ key, { distance, parents } ] of fromStart ) {
        if ( !all && distance + fromEnd.get( key ).distance !== path.steps.length ) continue;
        const row = graph.byKey.get( key );
        const node = {
            row,
            depth: distance,
            active: selected.has( row ),
            before: [],
            after: [],
            same: [],
        };
        byKey.set( key, node );
        ( layers[ distance ] ??= [] ).push( node );
        for ( const { from, links } of parents ) {
            const previous = byKey.get( from );
            const arc = connection( previous, node, links );
            previous.after.push( arc );
            node.before.push( arc );
            arcs.push( arc );
        }
    }

    // Order siblings near their shared neighbors. Keep positions independent
    // of the highlighted option so switching paths does not move the results.
    function order( layer, direction, other ) {
        for ( const node of layer ) {
            const adjacent = node[ direction ];
            node.weight = adjacent.length
                ? adjacent.reduce( ( sum, arc ) => sum + arc[ other ].rank, 0 ) / adjacent.length
                : node.rank;
        }
        layer.sort( ( a, b ) => a.weight - b.weight );
        layer.forEach( ( row, i ) => ( row.rank = ( i + 0.5 ) / layer.length ) );
    }
    layers[ 0 ][ 0 ].rank = 0.5;
    for ( const layer of layers.slice( 1 ) ) order( layer, 'before', 'previous' );
    for ( let i = layers.length - 2; i > 0; i-- ) order( layers[ i ], 'after', 'next' );
    for ( const layer of layers.slice( 1 ) ) order( layer, 'before', 'previous' );
    const rows = layers.flat();
    const sameLevel = [];
    for ( const node of rows ) {
        node.before.sort( ( a, b ) => a.previous.rank - b.previous.rank );
        node.after.sort( ( a, b ) => a.next.rank - b.next.rank );
        // A link within a level cannot advance a shortest path. List it
        // separately, once, in the direction of the first source record.
        for ( const [ key, records ] of graph.neighbors.get( node.row.key ) ) {
            const other = byKey.get( key );
            if ( other?.depth !== node.depth || records[ 0 ].from !== node.row.key ) continue;
            const edge = connection( node, other, records );
            node.same.push( edge );
            other.same.push( edge );
            sameLevel.push( edge );
        }
    }
    return {
        layers,
        rows,
        arcs,
        sameLevel,
        breadth: Math.max( ...layers.map( ( layer ) => layer.length ) ),
    };
}

function port( arcs, arc, size ) {
    if ( arcs.length === 1 ) return 0;
    const span = Math.min( size - 16, ( arcs.length - 1 ) * 15 );
    return span * ( arcs.indexOf( arc ) / ( arcs.length - 1 ) - 0.5 );
}

// Prefer a horizontal diagram. On phones and on long paths, place the
// start at the top and leave a separate column for distance labels.
export function chartBox( diagram, available ) {
    const n = diagram.layers.length;
    // Leave space for a step number between the two arrowheads of a
    // mutual mention, including on the narrowest horizontal diagrams.
    const across = 96 + ( n - 1 ) * 124;
    const down = 32 + 84 * diagram.breadth;
    const vertical = available < across && down <= across;
    const width = Math.max( available, vertical ? down : across );
    const nodeWidth = Math.floor(
        Math.min(
            vertical && width > 510 ? 238 : 140,
            vertical ? ( width - 32 ) / diagram.breadth - 10 : ( width - 22 - ( n - 1 ) * 50 ) / n,
        ),
    );
    const caption = nodeWidth >= 108;
    const stacked = caption && nodeWidth < 184;
    const nodeHeight = stacked ? 52 : 42;
    const height = vertical
        ? 66 + ( nodeHeight + 50 ) * ( n - 1 )
        : Math.max( 222, 48 + ( nodeHeight + 18 ) * diagram.breadth );
    return { vertical, width, height, nodeWidth, nodeHeight, caption, stacked };
}

export function placeChart( diagram, box ) {
    const { vertical, width, height, nodeWidth, nodeHeight } = box;
    const { layers, arcs } = diagram;
    const size = vertical ? nodeWidth : nodeHeight;
    const gap = vertical ? nodeHeight / 2 + 4 : nodeWidth / 2 + 4;
    const advance = vertical
        ? nodeHeight + 50
        : Math.min( 238, ( width - nodeWidth - 22 ) / ( layers.length - 1 ) );
    const start = vertical ? 33 : ( width - advance * ( layers.length - 1 ) ) / 2;
    const middle = vertical ? ( width + 22 ) / 2 : ( height + 30 ) / 2;
    const flip = ( u, v ) => ( vertical ? { x: v, y: u } : { x: u, y: v } );
    const labels = [];
    const positions = new Map();
    for ( const [ depth, layer ] of layers.entries() ) {
        const u = Math.round( start + depth * advance );
        labels.push( { ...flip( u, vertical ? 14 : 20 ), depth } );
        const span = vertical
            ? Math.min( width - 32, layer.length * ( nodeWidth + 38 ) )
            : Math.min( height - 40, layer.length * 95 );
        for ( const row of layer ) {
            const v = Math.round( middle + span * ( row.rank - 0.5 ) );
            positions.set( row, { ...flip( u, v ), u, v, row } );
        }
    }

    const point = ( u, v ) => ( vertical ? [ v, u ] : [ u, v ] );
    const steps = [];
    const edges = arcs
        .map( ( arc ) => {
            const { previous, next } = arc;
            const a = positions.get( previous ),
                b = positions.get( next );
            const left = a.u + gap,
                right = b.u - gap;
            const first = a.v + port( previous.after, arc, size );
            const last = b.v + port( next.before, arc, size );
            const u = ( left + right ) / 2;
            const v = ( first + last ) / 2;
            if ( arc.active ) steps[ previous.depth ] = { arc, ...flip( u, v ) };
            return { arc, left, right, first, last, u, v };
        } )
        .sort( ( a, b ) => Number( a.arc.active ) - Number( b.arc.active ) )
        .map( ( edge ) => {
            const marker = steps[ edge.arc.previous.depth ];
            const center = marker && ( vertical ? marker.x : marker.y );
            return { arc: edge.arc, curve: drawCurve( edge, point, center ) };
        } );
    return { ...box, labels, positions, edges, steps };
}

// A numbered circle belongs to one step. Keep a crossing branch clear of
// the circle so it cannot look like a second source for the same step.
function drawCurve( { arc, left, right, first, last, u, v }, point, center ) {
    let from = left,
        value = first;
    let path = 'M' + point( left, first );
    function join( to, end ) {
        const mid = ( from + to ) / 2;
        path += 'C' + point( mid, value ) + ' ' + point( mid, end ) + ' ' + point( to, end );
        from = to;
        value = end;
    }
    if ( !arc.active && center !== undefined ) {
        // These cubic curves are steepest at the midpoint. The tangent
        // gives a lower bound on clearance from the center of the circle.
        const slope = ( 2 * ( last - first ) ) / ( right - left );
        const side = v < center ? -1 : 1;
        if ( Math.abs( v - center ) < 13 * Math.hypot( 1, slope ) ) {
            const guard = center + side * 16;
            if ( ( first - guard ) * side < 0 ) join( u - 13, guard );
            if ( ( last - guard ) * side < 0 ) join( u + 13, guard );
        }
    }
    join( right, last );
    return path;
}

// Arrow keys follow the direction of the chart. Cross a layer at the
// nearest node, even when the next layer has fewer results.
export function chartNeighbor( diagram, node, vertical, key ) {
    const { rows, layers } = diagram;
    if ( key === 'Home' ) return rows[ 0 ];
    if ( key === 'End' ) return rows.at( -1 );
    const axis = vertical ? [ 'ArrowUp', 'ArrowDown' ] : [ 'ArrowLeft', 'ArrowRight' ];
    const normal = vertical ? [ 'ArrowLeft', 'ArrowRight' ] : [ 'ArrowUp', 'ArrowDown' ];
    const direction = ( keys ) => ( key === keys[ 0 ] ? -1 : key === keys[ 1 ] ? 1 : 0 );
    const delta = direction( axis );
    if ( delta ) {
        const next = layers[ node.depth + delta ];
        if ( next )
            return next.reduce( ( best, item ) =>
                Math.abs( item.rank - node.rank ) < Math.abs( best.rank - node.rank ) ? item : best,
            );
    }
    const offset = direction( normal );
    const layer = layers[ node.depth ];
    if ( offset ) return layer[ layer.indexOf( node ) + offset ];
}
