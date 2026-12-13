import { crossesBox } from './map-geometry.js';
import { groupHeaderHeight, groupInset } from './paper-groups.js';

// The card layout has 120-unit gaps. Use their center lines inside each group
// and leave a wider margin at the perimeter for group borders and headings.
const gutter = 60;
const clearance = 40;

function streetGrid( positions, frames ) {
    const columns = new Set();
    const rows = new Set();
    const obstacles = [];
    const terminals = new Map();
    const margin = gutter - groupInset;
    const outsideX = new Map();
    const outsideY = new Map();
    for ( const frame of frames ) {
        // Align the road beside a short row with the same gutter in a longer row.
        outsideX.set( frame.x - margin, frame.x - clearance );
        outsideX.set( frame.x + frame.w + margin, frame.x + frame.w + clearance );
        outsideY.set( frame.y + frame.h + margin, frame.y + frame.h + clearance );
        obstacles.push( { ...frame, h: groupHeaderHeight } );
        rows.add( frame.y - clearance );
    }
    for ( const [ key, box ] of positions ) {
        const { x, y, w, h } = box;
        const left = outsideX.get( x - gutter ) ?? x - gutter;
        const right = outsideX.get( x + w + gutter ) ?? x + w + gutter;
        columns.add( left );
        columns.add( right );
        rows.add( y + h / 2 );
        rows.add( outsideY.get( y + h + gutter ) ?? y + h + gutter );
        obstacles.push( box );
        terminals.set( key, {
            box,
            x: x + w / 2,
            y: y + h / 2,
            left,
            right,
            edges: [],
            index: terminals.size,
        } );
    }
    const blocked = obstacles.map( ( { x, y, w, h } ) => ( {
        x: x - clearance,
        y: y - clearance,
        w: w + 2 * clearance,
        h: h + 2 * clearance,
    } ) );
    function join( a, b ) {
        if ( !a || ( !a.box && blocked.some( ( box ) => crossesBox( a, b, box ) ) ) ) return;
        const vertical = a.x === b.x;
        const cost = Math.abs( a.x - b.x ) + Math.abs( a.y - b.y );
        a.edges.push( { next: b, cost, vertical } );
        b.edges.push( { next: a, cost, vertical } );
    }

    const xs = [ ...columns ].sort( ( a, b ) => a - b );
    const grid = new Map();
    let above;
    for ( const y of [ ...rows ].sort( ( a, b ) => a - b ) ) {
        const row = new Map();
        let prev;
        for ( const x of xs ) {
            const node = { x, y, edges: [] };
            row.set( x, node );
            join( above?.get( x ), node );
            join( prev, node );
            prev = node;
        }
        grid.set( y, row );
        above = row;
    }
    // Only a terminal can cross its own box, and only to the gutters on its sides.
    for ( const paper of terminals.values() ) {
        const row = grid.get( paper.y );
        join( paper, row.get( paper.left ) );
        join( paper, row.get( paper.right ) );
    }
    return terminals;
}

// Keep the cheapest arrival on each axis. A slightly longer straight route
// can save two turns. All links from one paper share its shortest-path tree.
function routesFrom( start ) {
    const horizontal = new Map();
    const vertical = new Map();
    const queue = [ { node: start, cost: 0, vertical: false } ];
    horizontal.set( start, queue[ 0 ] );
    for ( const arrival of queue ) {
        const { node } = arrival;
        if ( node.box && node !== start ) continue;
        if ( ( arrival.vertical ? vertical : horizontal ).get( node ) !== arrival ) continue;
        for ( const edge of node.edges ) {
            const paths = edge.vertical ? vertical : horizontal;
            const cost = arrival.cost + edge.cost + ( arrival.vertical === edge.vertical ? 0 : 120 );
            if ( paths.has( edge.next ) && paths.get( edge.next ).cost <= cost ) continue;
            const step = { node: edge.next, cost, vertical: edge.vertical, previous: arrival };
            paths.set( edge.next, step );
            queue.push( step );
        }
    }
    return ( end ) => {
        const points = [ { x: end.x, y: end.y } ];
        for ( let step = horizontal.get( end ); step; step = step.previous ) {
            if ( step.previous && step.vertical !== step.previous.vertical ) {
                const { x, y } = step.previous.node;
                points.push( { x, y } );
            }
        }
        points.push( { x: start.x, y: start.y } );
        points.reverse();
        const first = points[ 0 ];
        const last = points.at( -1 );
        first.x += ( Math.sign( points[ 1 ].x - first.x ) * start.box.w ) / 2;
        last.x += ( Math.sign( points.at( -2 ).x - last.x ) * end.box.w ) / 2;
        return points;
    };
}

export function paperRoadRoutes( positions, representatives, frames, connections ) {
    const grid = streetGrid( positions, frames );
    const trees = new Map();
    const routes = [];
    for ( const link of connections ) {
        const from = grid.get( representatives.get( link.from ) );
        const to = grid.get( representatives.get( link.to ) );
        if ( !from || !to || from === to ) continue;
        // Reverse links use the very same roads, even if two routes have equal cost.
        const reverse = from.index > to.index;
        const start = reverse ? to : from;
        if ( !trees.has( start ) ) trees.set( start, routesFrom( start ) );
        const points = trees.get( start )( reverse ? from : to );
        routes.push( { link, points: reverse ? points.reverse() : points } );
    }
    return routes;
}
