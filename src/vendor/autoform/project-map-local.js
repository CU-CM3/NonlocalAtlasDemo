// Adapted for Nonlocal Atlas from the MIT-licensed Autoform dependency graph.
/* A result's local dependency graph: pure, synchronous functions over the map's relations.json.
 *
 * relations.json lists what each result uses by its row in search.json. For one focus, the view is its reduced
 * ancestry: the transitive reduction of everything the focus uses, directly or not, where a result's depth is its
 * distance from the focus. Level 1 draws depth 2 and every direct use of the focus; level 2 adds depth 3; level 3 the
 * whole ancestry. Each level draws at most CAP results, the nearest first. Among what the focus builds on, a hub, a
 * result used by at least H others (the larger of 10 and the in-degree at the 98th percentile), is a chip, never a card.
 * A drawn result that no drawn edge reaches hangs from the last drawn result on a shortest reduced path by a "via n"
 * edge, n counting the results skipped. What the focus feeds into is its direct users, the most used first, up to FEEDS
 * of them, one step forward. Level 2 reaches two steps forward and level 3 three: a result's step is its shortest
 * distance from the focus through what uses what, and each step past the first draws, the most used first, up to FEEDS
 * of the results that use a card of the step before, linked only to those cards. Each step counts all its results, and
 * a result the focus builds on is never among them. A level that draws nothing the one below it does not adds nothing,
 * as for a result that builds on nothing and has nothing two steps forward.
 */
( () => {
    'use strict';

    const CAP = 150;
    const FEEDS = 8;
    const HUB_FLOOR = 10;
    const HUB_SHARE = 0.98;
    // World units, as the map's result cards: columns of cards, the focus's column at x = 0 and its uses to the left. The
    // focus is wider, so its title wraps onto fewer lines.
    const CARD_W = 200;
    const CARD_H = 64;
    const FOCUS_W = 300;
    const COLUMN_GAP = 96;
    const ROW_GAP = 20;

    // Each row's uses (statement links first, then links only in a proof) and its users, as flat arrays, and the hub
    // threshold. A use of no row throws, so no walk below leaves the graph.
    function graph( payload ) {
        const count = payload.status.length;
        const start = new Int32Array( count + 1 );
        for ( let row = 0; row < count; row++ ) {
            start[ row + 1 ] = start[ row ] + payload.uses[ row ].length + payload.proof[ row ].length;
        }
        const to = new Int32Array( start[ count ] );
        const proof = new Uint8Array( to.length );
        const indegree = new Int32Array( count );
        for ( let row = 0; row < count; row++ ) {
            let offset = start[ row ];
            for ( const [ kind, targets ] of [ payload.uses[ row ], payload.proof[ row ] ].entries() ) {
                for ( const target of targets ) {
                    if ( !Number.isInteger( target ) || target < 0 || target >= count ) {
                        throw new RangeError( 'row ' + row + ' uses no row ' + target );
                    }
                    to[ offset ] = target;
                    proof[ offset++ ] = kind;
                    indegree[ target ]++;
                }
            }
        }

        const userStart = new Int32Array( count + 1 );
        for ( let row = 0; row < count; row++ ) {
            userStart[ row + 1 ] = userStart[ row ] + indegree[ row ];
        }
        const cursor = userStart.slice( 0, count );
        const users = new Int32Array( to.length );
        for ( let row = 0; row < count; row++ ) {
            for ( let offset = start[ row ]; offset < start[ row + 1 ]; offset++ ) {
                users[ cursor[ to[ offset ] ]++ ] = row;
            }
        }
        const sorted = indegree.slice().sort();
        return {
            n: count,
            start,
            to,
            proof,
            userStart,
            users,
            indegree,
            hub: Math.max( HUB_FLOOR, sorted[ Math.ceil( HUB_SHARE * count ) - 1 ] ?? 0 ),
            statuses: payload.statuses,
            status: payload.status,
            digest: payload.rows_sha256,
            captions: payload.captions,
            caption: payload.caption,
            seen: new Int32Array( count ),
            at: new Int32Array( count ),
            stamp: 0,
        };
    }

    // Iterative postorder avoids recursion limits and skips back edges in cyclic inputs.
    function ancestry( graph, focus ) {
        const stamp = ++graph.stamp;
        const finished = [];
        const stack = [ { row: focus, offset: graph.start[ focus ] } ];
        graph.seen[ focus ] = stamp;
        while ( stack.length ) {
            const frame = stack[ stack.length - 1 ];
            if ( frame.offset === graph.start[ frame.row + 1 ] ) {
                finished.push( frame.row );
                stack.pop();
                continue;
            }
            const next = graph.to[ frame.offset++ ];
            if ( graph.seen[ next ] !== stamp ) {
                graph.seen[ next ] = stamp;
                stack.push( { row: next, offset: graph.start[ next ] } );
            }
        }
        finished.reverse();
        finished.forEach( ( row, index ) => {
            graph.at[ row ] = index;
        } );
        return finished;
    }

    // The transitive reduction of the ancestry, and each result's depth and parent on a shortest path from the focus in
    // it. Positions are indices into `order`. A result's children are taken nearest first, so a child some earlier child
    // reaches is implied by it; the reach of each result is a bitset over the positions after its own.
    function reduce( graph, order ) {
        const k = order.length;
        const words = ( k + 31 ) >>> 5;
        const reach = new Int32Array( k * words );
        const kids = new Array( k );
        const kind = new Array( k );
        for ( let i = k - 1; i >= 0; i-- ) {
            const u = order[ i ];
            const base = i * words;
            const list = [];
            for ( let e = graph.start[ u ]; e < graph.start[ u + 1 ]; e++ ) {
                const p = graph.at[ graph.to[ e ] ];
                if ( p > i ) list.push( p * 2 + graph.proof[ e ] );
            }
            list.sort( ( a, b ) => a - b );
            const keep = [];
            const kinds = [];
            for ( let j = 0; j < list.length; j++ ) {
                const child = list[ j ] >> 1;
                if ( reach[ base + ( child >>> 5 ) ] & ( 1 << ( child & 31 ) ) ) continue;
                keep.push( child );
                kinds.push( list[ j ] & 1 );
                reach[ base + ( child >>> 5 ) ] |= 1 << ( child & 31 );
                for ( let w = child >>> 5, other = child * words; w < words; w++ )
                    reach[ base + w ] |= reach[ other + w ];
            }
            kids[ i ] = keep;
            kind[ i ] = kinds;
        }
        const depth = new Int32Array( k ).fill( -1 );
        const parent = new Int32Array( k ).fill( -1 );
        const queue = [ 0 ];
        depth[ 0 ] = 0;
        for ( let head = 0; head < queue.length; head++ ) {
            const at = queue[ head ];
            kids[ at ].forEach( ( c ) => {
                if ( depth[ c ] < 0 ) {
                    depth[ c ] = depth[ at ] + 1;
                    parent[ c ] = at;
                    queue.push( c );
                }
            } );
        }
        return { kids, kind, depth, parent };
    }

    // The view of `focus` (a row) at `level` (1, 2 or 3), at most `cap` results drawn. Rows throughout:
    // nodes [{row, depth}] (depth is the column: 1 for a direct use), edges [user, used, proof] between the focus, the
    // drawn results, the feeds and the steps forward, via [user, used, skipped], chips and feeds (the most used first),
    // the feeds' total, ahead [{rows, total}] for steps 2 and 3 forward as far as the level reaches, and `total`, every
    // result the focus builds on, hubs too.
    function view( graph, focus, level, cap ) {
        const order = ancestry( graph, checked( graph, focus ) );
        return cut( graph, focus, order, reduce( graph, order ), level, cap || CAP );
    }

    // The three levels' views of `focus` from one walk of its ancestry, and `adds`: whether each level draws anything the
    // one below it does not, a card, an edge, a via edge, a feed, a chip or a step forward. Level 1 always adds.
    function levels( graph, focus, cap ) {
        const order = ancestry( graph, checked( graph, focus ) );
        const reduction = reduce( graph, order );
        const views = [ 1, 2, 3 ].map( ( level ) =>
            cut( graph, focus, order, reduction, level, cap || CAP ),
        );
        const drawn = views.map( ( v ) =>
            JSON.stringify( [
                v.nodes,
                v.edges.map( String ).sort(),
                v.via.map( String ).sort(),
                v.feeds,
                v.chips,
                v.ahead,
            ] ),
        );
        return {
            views,
            adds: drawn.map( ( key, index ) => !index || key !== drawn[ index - 1 ] ),
        };
    }

    // The focus, which must be a row.
    function checked( graph, focus ) {
        if ( !( Number.isInteger( focus ) && focus >= 0 && focus < graph.n ) )
            throw new RangeError( 'relations.json has no row ' + focus );
        return focus;
    }

    // One level's view, cut from the focus's ancestry in topological order and its reduction.
    function cut( graph, focus, order, reduction, level, cap ) {
        const k = order.length;
        const limit = level >= 3 ? Infinity : level + 1;
        const direct = new Set();
        for ( let e = graph.start[ focus ]; e < graph.start[ focus + 1 ]; e++ )
            direct.add( graph.at[ graph.to[ e ] ] );
        const wanted = [];
        const chips = [];
        for ( let p = 1; p < k; p++ ) {
            if ( !direct.has( p ) && reduction.depth[ p ] > limit ) continue;
            if ( graph.indegree[ order[ p ] ] >= graph.hub ) chips.push( order[ p ] );
            else wanted.push( p );
        }
        // Nearest first: direct uses, then by depth, then in search.json's order.
        wanted.sort(
            ( a, b ) =>
                direct.has( b ) - direct.has( a ) ||
                reduction.depth[ a ] - reduction.depth[ b ] ||
                order[ a ] - order[ b ],
        );
        const drawn = new Set( wanted.slice( 0, cap ) );
        const edges = [];
        const reached = new Set();
        drawn.forEach( ( q ) => {
            reduction.kids[ q ].forEach( ( c, index ) => {
                if ( drawn.has( c ) ) {
                    edges.push( [ order[ q ], order[ c ], reduction.kind[ q ][ index ] ] );
                    reached.add( c );
                }
            } );
        } );
        const kept = new Set( reduction.kids[ 0 ] );
        reduction.kids[ 0 ].forEach( ( c, index ) => {
            if ( drawn.has( c ) ) {
                edges.push( [ focus, order[ c ], reduction.kind[ 0 ][ index ] ] );
                reached.add( c );
            }
        } );
        // A direct use the reduction routes the long way round keeps its own edge from the focus.
        for ( let e = graph.start[ focus ]; e < graph.start[ focus + 1 ]; e++ ) {
            const used = graph.at[ graph.to[ e ] ];
            if ( drawn.has( used ) && !kept.has( used ) ) {
                edges.push( [ focus, order[ used ], graph.proof[ e ] ] );
                reached.add( used );
            }
        }
        const via = [];
        drawn.forEach( ( q ) => {
            if ( reached.has( q ) ) return;
            let skipped = 0;
            let up = reduction.parent[ q ];
            while ( up > 0 && !drawn.has( up ) ) {
                skipped++;
                up = reduction.parent[ up ];
            }
            via.push( [ order[ up ], order[ q ], skipped ] );
        } );
        const nodes = Array.from( drawn )
            .sort( ( a, b ) => a - b )
            .map( ( q ) => ( { row: order[ q ], depth: direct.has( q ) ? 1 : reduction.depth[ q ] } ) );
        // A user the focus also builds on (a cycle) is drawn in its column or listed as a chip, not again among the feeds.
        const chipped = new Set( chips );
        const users = Array.from(
            new Set( graph.users.subarray( graph.userStart[ focus ], graph.userStart[ focus + 1 ] ) ),
        ).filter(
            ( user ) =>
                !(
                    chipped.has( user ) ||
                    ( graph.seen[ user ] === graph.stamp && drawn.has( graph.at[ user ] ) )
                ),
        );
        const mostUsed = ( a, b ) => graph.indegree[ b ] - graph.indegree[ a ] || a - b;
        users.sort( mostUsed );
        const feeds = users.slice( 0, FEEDS );
        const forward = [];
        feeds.forEach( ( user ) => {
            forward.push( linkOf( graph, user, focus ) );
        } );
        // Steps 2 and 3 forward, as far as the level reaches. `step` holds every result of the step before, drawn or not,
        // so each result lands at its shortest distance; a column draws only results that use a card of the column before.
        const ahead = [];
        let step = users;
        let shown = feeds;
        const met = new Set( users );
        met.add( focus );
        for ( let d = 2; d <= level && step.length; d++ ) {
            const next = [];
            step.forEach( ( row ) => {
                for ( let i = graph.userStart[ row ]; i < graph.userStart[ row + 1 ]; i++ ) {
                    const user = graph.users[ i ];
                    if ( !met.has( user ) && graph.seen[ user ] !== graph.stamp ) {
                        met.add( user );
                        next.push( user );
                    }
                }
            } );
            if ( !next.length ) break;
            const before = new Set( shown );
            const rows = next
                .filter( ( user ) => usesAny( graph, user, before ) )
                .sort( mostUsed )
                .slice( 0, FEEDS );
            // One link to each card it uses, from its statement if it has one there: statement links come first.
            rows.forEach( ( user ) => {
                const linked = new Set();
                for ( let link = graph.start[ user ]; link < graph.start[ user + 1 ]; link++ ) {
                    const used = graph.to[ link ];
                    if ( before.has( used ) && !linked.has( used ) ) {
                        linked.add( used );
                        forward.push( [ user, used, graph.proof[ link ] ] );
                    }
                }
            } );
            ahead.push( { rows, total: next.length } );
            step = next;
            shown = rows;
        }
        return {
            focus,
            level,
            nodes,
            edges: edges.concat( forward ),
            via,
            chips: chips.sort( mostUsed ),
            feeds,
            feedsTotal: users.length,
            ahead,
            total: k - 1,
            hub: graph.hub,
        };
    }

    // `user`'s link to `used`, which it must use: [user, used, whether only in a proof].
    function linkOf( graph, user, target ) {
        const targets = graph.to.subarray( graph.start[ user ], graph.start[ user + 1 ] );
        const offset = targets.indexOf( target );
        return [ user, target, graph.proof[ graph.start[ user ] + offset ] ];
    }

    function usesAny( graph, row, candidates ) {
        const targets = graph.to.subarray( graph.start[ row ], graph.start[ row + 1 ] );
        return targets.some( ( target ) => candidates.has( target ) );
    }

    // Cards in columns, right to left: each step forward, the furthest first, the focus, then each depth. The focus is
    // FOCUS_W wide and `focusHeight` tall, CARD_H at least: the caller knows how much its title and the links at its sides
    // need. A column taller than `rows` cards wraps into more columns beside it, further out. Barycentre sweeps keep
    // linked cards level, so most edges run straight. Returns {boxes: {row: box}, more: [{x, y, n}], a point under each
    // column to the right that leaves n results out, for "+n more", bounds}.
    function layout( view, focusHeight ) {
        const columns = [];
        const links = new Map();
        function column( d ) {
            return columns[ d ] || ( columns[ d ] = [] );
        }
        function link( a, b ) {
            ( links.get( a ) || links.set( a, [] ).get( a ) ).push( b );
            ( links.get( b ) || links.set( b, [] ).get( b ) ).push( a );
        }
        view.nodes.forEach( ( node ) => {
            column( node.depth ).push( node.row );
        } );
        view.edges.concat( view.via ).forEach( ( edge ) => {
            link( edge[ 0 ], edge[ 1 ] );
        } );
        const rows = Math.max( 6, Math.ceil( Math.sqrt( view.nodes.length * 1.5 ) ) );
        const y = new Map( [ [ view.focus, 0 ] ] );
        const x = new Map();
        function stack( list ) {
            list.forEach( ( row, index ) => {
                y.set( row, ( index - ( list.length - 1 ) / 2 ) * ( CARD_H + ROW_GAP ) );
            } );
        }
        // The feeds in their order, the most used first; each step further forward in the order of the cards it uses.
        stack( view.feeds );
        view.ahead.forEach( ( column ) => {
            const list = column.rows.slice();
            const keys = new Map( list.map( ( row ) => [ row, centre( row ) ] ) );
            stack( list.sort( ( a, b ) => keys.get( a ) - keys.get( b ) || a - b ) );
        } );
        function place( list ) {
            list.forEach( ( row, index ) => {
                const height = Math.min( rows, list.length - Math.floor( index / rows ) * rows );
                y.set( row, ( ( index % rows ) - ( height - 1 ) / 2 ) * ( CARD_H + ROW_GAP ) );
            } );
        }
        function centre( row ) {
            const near = ( links.get( row ) || [] ).filter( ( other ) => y.has( other ) );
            return near.length
                ? near.reduce( ( sum, other ) => sum + y.get( other ), 0 ) / near.length
                : Infinity;
        }
        columns.forEach( ( list ) => {
            list.sort( ( a, b ) => a - b );
            place( list );
        } );
        // Outward from the focus, back in, and out again; ties keep search.json's order.
        [ 1, -1, 1 ].forEach( ( way ) => {
            const depths = columns.map( ( _list, d ) => d ).filter( ( d ) => columns[ d ] && d > 0 );
            if ( way < 0 ) depths.reverse();
            depths.forEach( ( d ) => {
                const keys = new Map( columns[ d ].map( ( row ) => [ row, centre( row ) ] ) );
                columns[ d ].sort( ( a, b ) => keys.get( a ) - keys.get( b ) || a - b );
                place( columns[ d ] );
            } );
        } );
        const step = CARD_W + COLUMN_GAP;
        let left = 0;
        const right = FOCUS_W + COLUMN_GAP;
        x.set( view.focus, 0 );
        // To the right, one column for each step forward: the feeds, then each step's.
        const forward = [ { rows: view.feeds, total: view.feedsTotal } ].concat( view.ahead );
        forward.forEach( ( column, i ) => {
            column.rows.forEach( ( row ) => {
                x.set( row, right + step * i );
            } );
        } );
        columns.forEach( ( list, d ) => {
            if ( !d || !list ) return;
            list.forEach( ( row, index ) => {
                x.set( row, -step * ( left + 1 + Math.floor( index / rows ) ) );
            } );
            left += Math.ceil( list.length / rows );
        } );
        const boxes = {};
        let x0 = 0;
        let y0 = 0;
        let x1 = CARD_W;
        let y1 = CARD_H;
        x.forEach( ( at, row ) => {
            const focus = row === view.focus;
            const h = focus ? Math.max( CARD_H, focusHeight || 0 ) : CARD_H;
            const box = ( boxes[ row ] = {
                x: at,
                y: y.get( row ) - h / 2,
                w: focus ? FOCUS_W : CARD_W,
                h,
            } );
            x0 = Math.min( x0, box.x );
            y0 = Math.min( y0, box.y );
            x1 = Math.max( x1, box.x + box.w );
            y1 = Math.max( y1, box.y + box.h );
        } );
        // Under each column to the right that leaves results out, the point for "+n more".
        const more = [];
        forward.forEach( ( column, i ) => {
            if ( column.total <= column.rows.length ) return;
            const at = {
                x: right + step * i,
                y: ( column.rows.length / 2 ) * ( CARD_H + ROW_GAP ) + 4,
                n: column.total - column.rows.length,
            };
            more.push( at );
            x1 = Math.max( x1, at.x + CARD_W );
            y1 = Math.max( y1, at.y + 24 );
        } );
        const pad = 40;
        return {
            boxes,
            more,
            bounds: { x: x0 - pad, y: y0 - pad, w: x1 - x0 + 2 * pad, h: y1 - y0 + 2 * pad },
        };
    }

    window.AutoformLocalGraph = {
        graph,
        view,
        levels,
        layout,
        constants: { CAP, FEEDS, CARD_W, CARD_H, FOCUS_W },
    };
} )();
