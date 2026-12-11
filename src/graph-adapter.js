import { mapGrid } from './paper-groups.js';

// Translate atlas records into the inputs used by the local Autoform layout adapters.
export const edgeLabels = {
    cites: 'Citation',
    uses: 'Uses a result',
    propagates_issue: 'Issue propagation',
    repairs: 'Revision',
};

const defaultStage = { w: 820, h: 580 };

// Snap opposite edges together so adjacent regions retain their order.
function paperBox( box ) {
    const snap = ( value ) => Math.round( value / mapGrid ) * mapGrid;
    const x = snap( box.x );
    const y = snap( box.y );
    return {
        ...box,
        x,
        y,
        w: Math.max( mapGrid, snap( box.x + box.w ) - x ),
        h: Math.max( mapGrid, snap( box.y + box.h ) - y ),
    };
}

function indexedChildren( { tasks, claims } ) {
    const children = new Map();
    for ( const [ kind, records ] of [
        [ 'task', tasks ],
        [ 'claim', claims ],
    ] ) {
        for ( const { id, title, paperId } of records ) {
            if ( !children.has( paperId ) ) children.set( paperId, [] );
            children.get( paperId ).push( { id, title, kind } );
        }
    }
    return children;
}

function region( { id, title } ) {
    return { id, title, results: 1 };
}

function placedChildren( rows, boxes ) {
    return rows.map( ( { id, kind } ) => ( { id, kind, box: boxes[ id ] } ) );
}

export function mapLayout( data, focusPaper = null, stage = defaultStage ) {
    const engine = globalThis.AutoformMapLayout;
    const children = indexedChildren( data );
    if ( focusPaper ) {
        if ( !data.papers.some( ( paper ) => paper.id === focusPaper ) ) {
            return { nodes: [], bounds: { x: 0, y: 0, ...defaultStage } };
        }
        const rows = children.get( focusPaper ) || [];
        const layout = engine.packLevels( { regions: rows.map( region ), region_edges: [] }, stage );
        return { nodes: placedChildren( rows, layout.boxes ), bounds: layout.root };
    }
    const regions = data.papers.map( ( { id, shortTitle } ) => ( {
        id,
        title: shortTitle,
        results: Math.max( 1, children.get( id )?.length || 0 ),
    } ) );
    const layout = engine.packLevels( { regions, region_edges: [] }, stage );
    const nodes = data.papers.flatMap( ( { id } ) => {
        const rows = children.get( id ) || [];
        const box = paperBox( layout.boxes[ id ] );
        const boxes = engine.packPart(
            { part: { id }, children: rows.map( region ), results: [], edges: [] },
            box,
            stage,
        );
        return [ { id, kind: 'paper', box }, ...placedChildren( rows, boxes ) ];
    } );
    return { nodes, bounds: layout.root };
}

export function dependencyLayout( data, focusId, kind = 'uses' ) {
    const engine = globalThis.AutoformLocalGraph;
    const records = kind === 'cites' ? data.papers : data.claims;
    const indices = new Map( records.map( ( { id }, index ) => [ id, index ] ) );
    if ( !indices.has( focusId ) )
        return { nodes: [], edges: [], bounds: { x: 0, y: 0, w: 800, h: 400 } };
    const edges = data.edges.filter(
        ( edge ) => edge.kind === kind && indices.has( edge.from ) && indices.has( edge.to ),
    );
    const dependencies = records.map( () => [] );
    for ( const edge of edges ) dependencies[ indices.get( edge.from ) ].push( indices.get( edge.to ) );
    const graph = engine.graph( {
        status: records.map( () => 0 ),
        statuses: [ 'unreviewed' ],
        uses: dependencies,
        proof: records.map( () => [] ),
    } );
    const neighborhood = engine.view( graph, indices.get( focusId ), 3 );
    const { boxes, bounds } = engine.layout( neighborhood, 100 );
    const nodes = Object.entries( boxes ).map( ( [ index, box ] ) => ( {
        id: records[ index ].id,
        box: kind === 'cites' ? paperBox( box ) : box,
        kind: kind === 'cites' ? 'paper' : 'claim',
    } ) );
    const visible = new Set( nodes.map( ( { id } ) => id ) );
    // The engine may reduce transitive links. Keep original records and directions for inspection.
    return {
        nodes,
        edges: edges.filter( ( { from, to } ) => visible.has( from ) && visible.has( to ) ),
        bounds,
    };
}

function routedCitation( edge, routes ) {
    const route = routes.find(
        ( { from, to } ) =>
            ( from === edge.from && to === edge.to ) || ( to === edge.from && from === edge.to ),
    );
    if ( !route ) return edge;
    const pairs = [];
    for ( let index = 0; index < route.points.length; index += 2 )
        pairs.push( route.points.slice( index, index + 2 ) );
    if ( route.from !== edge.from ) pairs.reverse();
    return { ...edge, points: pairs.flat() };
}

function citationBounds( nodes, edges, fallback ) {
    if ( !nodes.length ) return fallback;
    const xs = nodes.flatMap( ( { box } ) => [ box.x, box.x + box.w ] );
    const ys = nodes.flatMap( ( { box } ) => [ box.y, box.y + box.h ] );
    for ( const { points = [] } of edges ) {
        for ( let index = 0; index < points.length; index += 2 ) {
            xs.push( points[ index ] );
            ys.push( points[ index + 1 ] );
        }
    }
    const left = Math.min( ...xs );
    const top = Math.min( ...ys );
    return {
        x: left - 25,
        y: top - 25,
        w: Math.max( ...xs ) - left + 50,
        h: Math.max( ...ys ) - top + 50,
    };
}

export function citationLayout( data, stage = defaultStage ) {
    const engine = globalThis.AutoformMapLayout;
    const citations = data.edges.filter( ( edge ) => edge.kind === 'cites' );
    const pairs = citations.map( ( { from, to } ) => [ from, to, 1, 0 ] );
    const box = {
        x: 0,
        y: 0,
        w: Math.max( 600, stage.w ),
        h: Math.max( 500, stage.h ),
        unit: 1,
        band: 0,
    };
    const { cards } = engine.layoutCommunity( data.papers, pairs, [], box );
    for ( const { id } of data.papers ) cards[ id ] = paperBox( cards[ id ] );
    const routes = engine.bundleEdges( cards, pairs, { ...box, margin: 30 }, true );
    const edges = citations.map( ( edge ) => routedCitation( edge, routes ) );
    const nodes = data.papers.map( ( { id } ) => ( { id, kind: 'paper', box: cards[ id ] } ) );
    return { nodes, edges, bounds: citationBounds( nodes, edges, box ) };
}

function tieredRoute( edge, index, boxes ) {
    const source = boxes.get( edge.from );
    const target = boxes.get( edge.to );
    const x1 = source.x + ( target.x >= source.x ? source.w : 0 );
    const x2 = target.x + ( source.x >= target.x ? target.w : 0 );
    const y1 = source.y + source.h / 2;
    const y2 = target.y + target.h / 2;
    const mid =
        source.x === target.x
            ? source.x + source.w + 20 + ( index % 4 ) * 6
            : ( x1 + x2 ) / 2 + ( ( index % 5 ) - 2 ) * 4;
    return { ...edge, points: [ x1, y1, mid, y1, mid, y2, x2, y2 ] };
}

export function tieredLayout( data, { tier = 'all', cluster = 'all', focus = null } = {} ) {
    const citations = data.edges.filter( ( { kind } ) => kind === 'cites' );
    const adjacent = new Set( [ focus ] );
    if ( focus ) {
        for ( const { from, to } of citations ) {
            if ( from === focus || to === focus ) {
                adjacent.add( from );
                adjacent.add( to );
            }
        }
    }
    const papers = data.papers.filter(
        ( paper ) =>
            ( tier === 'all' || paper.tier === tier ) &&
            ( cluster === 'all' || paper.cluster === cluster ) &&
            ( !focus || adjacent.has( paper.id ) ),
    );
    const core = papers.filter( ( paper ) => paper.tier === 'core' );
    const related = papers.filter( ( paper ) => paper.tier !== 'core' );
    const columns = [
        core,
        related.filter( ( _, index ) => index % 2 === 0 ),
        related.filter( ( _, index ) => index % 2 === 1 ),
    ];
    const width = 220;
    const height = 60;
    const columnStride = width + 70;
    const rowStride = 80;
    const nodes = columns.flatMap( ( column, columnIndex ) =>
        column.map( ( { id }, rowIndex ) => ( {
            id,
            kind: 'paper',
            box: { x: columnIndex * columnStride, y: rowIndex * rowStride, w: width, h: height },
        } ) ),
    );
    const boxes = new Map( nodes.map( ( { id, box } ) => [ id, box ] ) );
    const edges = citations
        .filter( ( { from, to } ) => boxes.has( from ) && boxes.has( to ) )
        .map( ( edge, index ) => tieredRoute( edge, index, boxes ) );
    const rows = Math.max( 1, ...columns.map( ( column ) => column.length ) );
    return {
        nodes,
        edges,
        bounds: {
            x: -25,
            y: -25,
            w: ( related.length ? 2 : 0 ) * columnStride + width + 50,
            h: ( rows - 1 ) * rowStride + height + 50,
        },
    };
}
