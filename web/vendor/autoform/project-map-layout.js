// Adapted for Nonlocal Atlas from the MIT-licensed Autoform map layout.
/* Multiscale map layout: pure, synchronous functions over the autoform-project-map/v1 payload.
 * World units are stage pixels at the opening pose. A part's children are packed as if the part
 * were fitted to the stage, so every level reads the same at its own zoom; a parent's box never
 * changes once placed, so zooming in reveals its children inside it, whatever loads first. Pack
 * once per load and refit the camera on resize; re-pack only when the stage turns between portrait
 * and landscape. Edges are [user, used, statement, proof]; routes run from the used part to its
 * user, only through the gaps between boxes, so no route crosses a box or its label.
 */
( () => {
    'use strict';

    // Screen pixels at the zoom where a part is fitted to the stage. A header band holds a 15 px
    // title and a 12 px status line, and a box keeps room below it for what zooming in reveals; a
    // box narrower or shorter than MIN_W by MIN_H gets its label deeper in. GAP is wide enough for
    // a few lanes of routes between neighbouring boxes.
    const BAND = 52;
    const BAND2 = 72;
    const PAD = 12;
    const GAP = 16;
    const MIN_W = 150;
    const MIN_H = 120;
    const ASPECT = 1.6;
    const LANE = 5;
    const RADIUS = 6;
    // Routes' ends are spread over the middle PORT_SPREAD of a box's side, PORT_EDGE of it clear of each end.
    const PORT_EDGE = 0.15;
    const PORT_SPREAD = 0.7;
    // Mean advance of a 15 px semibold title character, for choosing one or two title lines.
    const TITLE_EM = 8.4;
    // The band height a lone title line needs, and a compact one: a 13 px title in a box at
    // least COMPACT_W wide, so narrow parts are still named.
    const LABEL_BAND = 36;
    const COMPACT_BAND = 20;
    const COMPACT_W = 60;
    // The advance between wrapped title lines, and the extra rows the progress and API details take.
    const LINE = 20;
    const COMPACT_LINE = 16;
    const DETAIL_LINE = 18;
    // The most routes a sibling set shows at rest; the rest appear with their parts.
    const MAX_REST = 18;

    function byKey( a, b ) {
        return a < b ? -1 : a > b ? 1 : 0;
    }
    function inset( rect, d ) {
        return {
            x: rect.x + d,
            y: rect.y + d,
            w: Math.max( 0, rect.w - 2 * d ),
            h: Math.max( 0, rect.h - 2 * d ),
        };
    }
    // World units per screen pixel at the zoom that fits this content box to the stage.
    function unitsPerPixel( content, stage ) {
        return Math.max( content.w / stage.w, content.h / stage.h );
    }
    // A box's content area; its margin is the padding beside and below it, where routes may run.
    function contentOf( box ) {
        const unit = box.unit;
        const band = box.band === undefined ? BAND : box.band;
        const pad = box.pad === undefined ? PAD : box.pad;
        return {
            x: box.x + pad * unit,
            y: box.y + band * unit,
            w: Math.max( 0, box.w - 2 * pad * unit ),
            h: Math.max( 0, box.h - ( band + pad ) * unit ),
            margin: pad * unit,
        };
    }
    // A title too long for one line at this width takes two, when the box is tall enough for both.
    function bandFor( title, box ) {
        const width = box.w / box.unit - 2 * PAD;
        const height = box.h / box.unit;
        return ( title || '' ).length * TITLE_EM > width && height >= BAND2 + PAD ? BAND2 : BAND;
    }

    // Prerequisites first: a weighted greedy feedback-arc order (Eades, Lin and Smyth), so most link
    // weight runs forward. Ties keep the payload's order, which is the book's reading order.
    function dependencyOrder( items, edges ) {
        const order = items.map( ( { id } ) => id );
        const remaining = new Set( order );
        const prerequisites = new Map( order.map( ( id ) => [ id, new Map() ] ) );
        const dependents = new Map( order.map( ( id ) => [ id, new Map() ] ) );

        function addWeight( index, from, to, weight ) {
            const neighbors = index.get( from );
            neighbors.set( to, ( neighbors.get( to ) ?? 0 ) + weight );
        }
        for ( const [ user, used, statement, proof ] of edges ) {
            const weight = ( statement || 0 ) + ( proof || 0 );
            if ( user === used || !weight || !remaining.has( user ) || !remaining.has( used ) ) continue;
            addWeight( dependents, used, user, weight );
            addWeight( prerequisites, user, used, weight );
        }

        function remainingWeight( neighbors ) {
            let total = 0;
            for ( const [ id, weight ] of neighbors ) {
                if ( remaining.has( id ) ) total += weight;
            }
            return total;
        }
        const first = [];
        const last = [];
        while ( remaining.size ) {
            const source = order.find(
                ( id ) => remaining.has( id ) && !remainingWeight( prerequisites.get( id ) ),
            );
            if ( source !== undefined ) {
                first.push( source );
                remaining.delete( source );
                continue;
            }

            const sink = order.findLast(
                ( id ) => remaining.has( id ) && !remainingWeight( dependents.get( id ) ),
            );
            if ( sink !== undefined ) {
                last.push( sink );
                remaining.delete( sink );
                continue;
            }

            // A cycle remains. Choose the member with the greatest forward weight.
            let best;
            let bestScore = -Infinity;
            for ( const id of remaining ) {
                const score =
                    remainingWeight( dependents.get( id ) ) - remainingWeight( prerequisites.get( id ) );
                if ( score > bestScore ) {
                    best = id;
                    bestScore = score;
                }
            }
            first.push( best );
            remaining.delete( best );
        }
        return first.concat( last.reverse() );
    }

    // Reserve the minimum for undersized shares, then redistribute the remaining space.
    function fill( values, total, minimum ) {
        const result = values.slice();
        const fixed = new Set();
        const floor = Math.min( minimum, total / values.length );
        while ( fixed.size < values.length ) {
            let available = total;
            let totalWeight = 0;
            for ( const [ index, weight ] of values.entries() ) {
                if ( fixed.has( index ) ) available -= floor;
                else totalWeight += weight;
            }
            const scale = totalWeight ? available / totalWeight : 0;
            const previousSize = fixed.size;
            for ( const [ index, weight ] of values.entries() ) {
                if ( fixed.has( index ) ) continue;
                const share = weight * scale;
                if ( share < floor ) fixed.add( index );
                result[ index ] = Math.max( floor, share );
            }
            if ( previousSize === fixed.size ) break;
        }
        return result;
    }

    // Ordered strip treemap: rows top to bottom, items left to right in the given order. A row closes
    // when the next item would worsen its worst aspect ratio (against ASPECT, since labels run across)
    // or would leave an item narrower than minW. Areas follow the weights where the minimums allow;
    // when the box cannot give every item a readable size, the minimums go and every item keeps a
    // good shape instead, so zooming in makes it readable.
    function strips( order, weightOf, box, minW, minH, aspect ) {
        let total = 0;
        order.forEach( ( id ) => {
            total += weightOf( id );
        } );
        const scale = total ? ( box.w * box.h ) / total : 0;
        function worst( items, area ) {
            const height = area / box.w;
            let ratio = 1;
            items.forEach( ( id ) => {
                const r = ( weightOf( id ) * scale ) / height / height / aspect;
                ratio = Math.max( ratio, r, 1 / r );
            } );
            return ratio;
        }
        function group( perRow ) {
            const rows = [];
            let row = [];
            let rowArea = 0;
            order.forEach( ( id ) => {
                const area = weightOf( id ) * scale;
                if (
                    row.length &&
                    ( row.length >= perRow ||
                        worst( row.concat( [ id ] ), rowArea + area ) > worst( row, rowArea ) )
                ) {
                    rows.push( { ids: row, area: rowArea } );
                    row = [];
                    rowArea = 0;
                }
                row.push( id );
                rowArea += area;
            } );
            if ( row.length ) rows.push( { ids: row, area: rowArea } );
            // A last row flatter than the merged one joins the row above.
            if ( rows.length > 1 ) {
                const last = rows[ rows.length - 1 ];
                const prev = rows[ rows.length - 2 ];
                const merged = prev.ids.concat( last.ids );
                if (
                    merged.length <= perRow &&
                    worst( merged, prev.area + last.area ) <
                        Math.max( worst( prev.ids, prev.area ), worst( last.ids, last.area ) )
                ) {
                    rows.splice( rows.length - 2, 2, { ids: merged, area: prev.area + last.area } );
                }
            }
            return rows;
        }
        const perRow = Math.max( 1, Math.floor( box.w / minW ) );
        const rows = group( perRow );
        // Too many rows to give each a readable height: merge the neighbours that suffer least.
        const maxRows = Math.max( 1, Math.floor( box.h / minH ) );
        while ( rows.length > maxRows ) {
            let best = -1;
            let bestCost = Infinity;
            for ( let i = 0; i + 1 < rows.length; i++ ) {
                if ( rows[ i ].ids.length + rows[ i + 1 ].ids.length > perRow ) continue;
                const cost = worst(
                    rows[ i ].ids.concat( rows[ i + 1 ].ids ),
                    rows[ i ].area + rows[ i + 1 ].area,
                );
                if ( cost < bestCost ) {
                    bestCost = cost;
                    best = i;
                }
            }
            if ( best < 0 ) break;
            rows.splice( best, 2, {
                ids: rows[ best ].ids.concat( rows[ best + 1 ].ids ),
                area: rows[ best ].area + rows[ best + 1 ].area,
            } );
        }
        function place( rows, floorW, floorH ) {
            const heights = fill(
                rows.map( ( r ) => r.area ),
                box.h,
                floorH,
            );
            const rects = {};
            let y = box.y;
            rows.forEach( ( r, index ) => {
                const widths = fill( r.ids.map( weightOf ), box.w, floorW );
                let x = box.x;
                r.ids.forEach( ( id, k ) => {
                    rects[ id ] = { x, y, w: widths[ k ], h: heights[ index ], row: index };
                    x += widths[ k ];
                } );
                y += heights[ index ];
            } );
            // Each item's zoom, against this level's, at which its box is big enough for its label; a
            // sliver needs a lot. Their geometric mean weighs every item alike, large or small.
            let worst = 0;
            let logs = 0;
            let count = 0;
            for ( const id in rects ) {
                const r = rects[ id ];
                const zoom = Math.max( minW / Math.max( r.w, 1e-9 ), minH / Math.max( r.h, 1e-9 ) );
                worst = Math.max( worst, zoom );
                logs += Math.log( zoom );
                count++;
            }
            return { rects, readable: worst <= 1 / 0.99, zoom: Math.exp( logs / count ) };
        }
        const kept = place( rows, minW, minH );
        return kept.readable ? [ kept ] : [ kept, place( group( Infinity ), 0, 0 ) ];
    }

    // Strips run across a box, or down it as columns. A layout where every item is readable wins,
    // rows first, since they read like text. Otherwise the one whose items become readable soonest
    // as the camera closes in wins: a wide box with one dominant item would otherwise give it a flat
    // full-width row, and a flat box would give its children slivers.
    function transpose( rect ) {
        return { x: rect.y, y: rect.x, w: rect.h, h: rect.w, row: rect.row };
    }
    // Area grows with the square root of a part's statements, so a small part stays a usable box
    // beside a large one; the label carries the count.
    function packOrdered( order, weights, titles, content, unit ) {
        const gap = GAP * unit;
        const weightOf = ( id ) => Math.sqrt( Math.max( weights.get( id ), 1 ) );
        const minW = MIN_W * unit + gap;
        const minH = MIN_H * unit + gap;
        const candidates = strips( order, weightOf, content, minW, minH, ASPECT ).map( ( layout ) =>
            Object.assign( layout, { columns: false } ),
        );
        strips( order, weightOf, transpose( content ), minH, minW, 1 / ASPECT ).forEach( ( layout ) => {
            const rects = {};
            for ( const key in layout.rects ) rects[ key ] = transpose( layout.rects[ key ] );
            candidates.push( Object.assign( layout, { rects, columns: true } ) );
        } );
        const packed =
            candidates.filter( ( layout ) => layout.readable )[ 0 ] ||
            candidates.reduce( ( best, layout ) => ( layout.zoom < best.zoom * 0.98 ? layout : best ) );
        const rects = packed.rects;
        const columns = packed.columns;
        // Gaps shrink in a row of small items, so a small box keeps its shape instead of vanishing.
        const margin = new Map();
        order.forEach( ( id ) => {
            const r = rects[ id ];
            const d = Math.min( gap, 0.25 * r.w, 0.25 * r.h );
            margin.set( r.row, Math.min( margin.has( r.row ) ? margin.get( r.row ) : gap, d ) );
        } );
        const boxes = {};
        order.forEach( ( id, index ) => {
            const r = inset( rects[ id ], margin.get( rects[ id ].row ) / 2 );
            const box = {
                x: r.x,
                y: r.y,
                w: r.w,
                h: r.h,
                unit,
                row: rects[ id ].row,
                axis: columns ? 'columns' : 'rows',
            };
            // A box too small for a whole band keeps most of its height for its content, so what it
            // holds still opens as the camera closes in; its label waits until the band is tall enough.
            box.band = Math.min( bandFor( titles.get( id ), box ), ( 0.4 * r.h ) / unit );
            box.pad = Math.min( PAD, ( 0.1 * Math.min( r.w, r.h ) ) / unit );
            boxes[ id ] = box;
        } );
        Object.defineProperty( boxes, '$readable', { value: packed.readable } );
        return boxes;
    }

    function summaries( list ) {
        return list.map( ( part ) => ( { id: part.id, title: part.title, weight: part.results } ) );
    }
    function weightsOf( items ) {
        return new Map( items.map( ( item ) => [ item.id, item.weight ] ) );
    }
    function titlesOf( items ) {
        return new Map( items.map( ( item ) => [ item.id, item.title ] ) );
    }

    // The regions, from index.json, at their native size: the opening pose is zoom 1, top-aligned.
    // When the stage is too short for every region at a readable size (a phone with many regions),
    // the world grows downward and the map scrolls. The returned content box is the area the regions
    // are packed in.
    function packLevels( index, stage ) {
        const regions = summaries( index.regions );
        const order = dependencyOrder( regions, index.region_edges || [] );
        let height = stage.h;
        let root;
        let content;
        let packed;
        for ( let attempt = 0; attempt <= regions.length; attempt++ ) {
            root = { x: 0, y: 0, w: stage.w, h: height, unit: 1, depth: 0 };
            content = Object.assign( inset( root, PAD ), { margin: PAD } );
            packed = packOrdered( order, weightsOf( regions ), titlesOf( regions ), content, 1 );
            if ( packed.$readable ) break;
            height += MIN_H + GAP;
        }
        const boxes = {};
        for ( const id in packed ) boxes[ id ] = Object.assign( { depth: 1, parent: null }, packed[ id ] );
        return { root, content, boxes };
    }

    // A part's children inside its box, when its file loads. A part that also holds results of its
    // own opens with an "own results" box, keyed by the part id with "#results" appended; beside
    // other children it has a band for the page's title for it, and alone it is the part's whole
    // content.
    function packPart( partData, box, stage ) {
        const items = summaries( partData.children || [] );
        const own = ( partData.results || [] ).length;
        const id = partData.part.id;
        const ownId = id + '#results';
        const content = contentOf( box );
        const boxes = {};
        const unit = unitsPerPixel( content, stage );
        if ( !items.length ) {
            if ( own )
                boxes[ ownId ] = Object.assign(
                    { depth: box.depth + 1, parent: id, own: true, unit, row: 0, band: 0, pad: 0 },
                    content,
                );
            return boxes;
        }
        const order = dependencyOrder( items, partData.edges || [] );
        const weights = weightsOf( items );
        const titles = titlesOf( items );
        if ( own ) {
            order.unshift( ownId );
            weights.set( ownId, own );
        }
        const packed = packOrdered( order, weights, titles, content, unit );
        for ( const child in packed ) {
            boxes[ child ] = Object.assign( { depth: box.depth + 1, parent: id }, packed[ child ] );
            if ( child === ownId ) boxes[ child ].own = true;
        }
        return boxes;
    }

    // One route per linked sibling pair, from the used part to its user; a pair linked both ways is
    // one route with a head at each end, its source the heavier side's used part. Unless everyRoute
    // is set, only the central routes are marked `rest`, at most four for every five boxes and never
    // more than MAX_REST: heaviest first, preferring routes that reach boxes no such route reaches
    // yet. Every route has an orthogonal path through the gaps of area, never in a band.
    function bundleEdges( boxes, edges, area, everyRoute ) {
        const pairs = new Map();
        edges.forEach( ( edge ) => {
            const user = edge[ 0 ];
            const used = edge[ 1 ];
            if ( !boxes[ user ] || !boxes[ used ] || user === used ) return;
            const a = used < user ? used : user;
            const b = used < user ? user : used;
            const key = a + '\u0000' + b;
            if ( !pairs.has( key ) ) pairs.set( key, { a, b, ab: [ 0, 0 ], ba: [ 0, 0 ] } );
            const pair = pairs.get( key );
            const side = used === a ? pair.ab : pair.ba;
            side[ 0 ] += edge[ 2 ] || 0;
            side[ 1 ] += edge[ 3 ] || 0;
        } );
        const routes = Array.from( pairs.keys() )
            .sort( byKey )
            .map( ( key ) => {
                const pair = pairs.get( key );
                const forward = pair.ab[ 0 ] + pair.ab[ 1 ];
                const backward = pair.ba[ 0 ] + pair.ba[ 1 ];
                const flip = backward > forward;
                const main = flip ? pair.ba : pair.ab;
                const other = flip ? pair.ab : pair.ba;
                const weight = forward + backward;
                return {
                    from: flip ? pair.b : pair.a,
                    to: flip ? pair.a : pair.b,
                    both: forward > 0 && backward > 0,
                    weights: [ main[ 0 ], main[ 1 ], other[ 0 ], other[ 1 ] ],
                    kind: main[ 0 ] + other[ 0 ] > 0 ? 'statement' : 'proof',
                    weight,
                    rest: false,
                };
            } );
        const byWeight = routes
            .slice()
            .sort( ( p, q ) => q.weight - p.weight || byKey( p.from + p.to, q.from + q.to ) );
        const budget = everyRoute
            ? Infinity
            : Math.min( MAX_REST, Math.max( 1, Math.round( Object.keys( boxes ).length * 0.8 ) ) );
        let shown = 0;
        const reached = new Set();
        // Routes between two unreached boxes first, then routes reaching one, then the heaviest others.
        [ 2, 1, 0 ].forEach( ( fresh ) => {
            byWeight.forEach( ( route ) => {
                const count = ( reached.has( route.from ) ? 0 : 1 ) + ( reached.has( route.to ) ? 0 : 1 );
                if ( route.rest || shown >= budget || count < fresh ) return;
                route.rest = true;
                shown++;
                reached.add( route.from );
                reached.add( route.to );
            } );
        } );
        if ( routes.length ) {
            const first = boxes[ routes[ 0 ].from ];
            if ( first.axis === 'columns' ) {
                // Route in the transposed picture, where the columns are rows, then turn it back.
                const flipped = {};
                for ( const id in boxes )
                    flipped[ id ] = Object.assign( {}, boxes[ id ], transpose( boxes[ id ] ) );
                // Transposed, the left margin is the top one, which is the parent's band: never route there.
                routeThroughGaps(
                    routes,
                    flipped,
                    Object.assign( transpose( area ), { margin: area.margin } ),
                    true,
                );
                routes.forEach( ( route ) => {
                    for ( let k = 0; k < route.points.length; k += 2 ) {
                        const t = route.points[ k ];
                        route.points[ k ] = route.points[ k + 1 ];
                        route.points[ k + 1 ] = t;
                    }
                } );
            } else routeThroughGaps( routes, boxes, area );
        }
        return routes;
    }

    // The gaps of a strip layout: a corridor between each pair of rows and below the last, and in
    // each row the gaps between neighbours plus the side margins. A route leaves its source through
    // the side facing its target, runs along corridors and down or up through row gaps, and enters
    // its target the same way. Routes sharing a corridor or gap take separate lanes.
    function routeThroughGaps( routes, boxes, area, noLeftMargin ) {
        const ids = Object.keys( boxes );
        const unit = boxes[ ids[ 0 ] ].unit;
        let rows = [];
        ids.forEach( ( id ) => {
            const box = boxes[ id ];
            const r = box.row || 0;
            if ( !rows[ r ] ) rows[ r ] = { top: Infinity, bottom: -Infinity, ids: [] };
            rows[ r ].top = Math.min( rows[ r ].top, box.y );
            rows[ r ].bottom = Math.max( rows[ r ].bottom, box.y + box.h );
            rows[ r ].ids.push( id );
        } );
        rows = rows.filter( Boolean );
        const rowOf = new Map();
        rows.forEach( ( row, r ) => {
            row.ids.sort( ( p, q ) => boxes[ p ].x - boxes[ q ].x );
            row.ids.forEach( ( id ) => {
                rowOf.set( id, r );
            } );
        } );
        const margin = area.margin === undefined ? PAD * unit : area.margin;
        const left = area.x - margin / 2;
        const right = area.x + area.w + margin / 2;
        const floor = area.y + area.h + margin / 2;
        // corridor[c] lies above row c (c = 1 .. rows.length - 1) or below the last row (c = rows.length).
        function corridorY( c ) {
            return c < rows.length
                ? ( rows[ c - 1 ].bottom + rows[ c ].top ) / 2
                : ( rows[ c - 1 ].bottom + floor ) / 2;
        }
        function corridorWidth( c ) {
            return c < rows.length ? rows[ c ].top - rows[ c - 1 ].bottom : floor - rows[ c - 1 ].bottom;
        }
        // The passages through row r: the margins and the gaps between neighbours. With area.localEnds, also just past the
        // row's own ends where a short row leaves room, so a route skips it there rather than round the whole layout.
        function passages( r ) {
            const list = [ { x: right, width: margin, key: 'R' } ];
            if ( !noLeftMargin ) list.push( { x: left, width: margin, key: 'L' } );
            const row = rows[ r ].ids;
            if ( area.localEnds ) {
                const first = boxes[ row[ 0 ] ];
                const last = boxes[ row[ row.length - 1 ] ];
                if ( first.x - area.x > margin )
                    list.push( { x: first.x - margin / 2, width: margin, key: '<' + r } );
                if ( area.x + area.w - last.x - last.w > margin )
                    list.push( { x: last.x + last.w + margin / 2, width: margin, key: '>' + r } );
            }
            for ( let k = 0; k + 1 < row.length; k++ ) {
                const a = boxes[ row[ k ] ];
                const b = boxes[ row[ k + 1 ] ];
                list.push( { x: ( a.x + a.w + b.x ) / 2, width: b.x - a.x - a.w, key: String( k ) } );
            }
            return list;
        }
        const hSegments = new Map();
        const vSegments = new Map();
        // A route's leg along a corridor or through a passage, in the lane list of its gap; lanes() sets its offset.
        function leg( route, map, key, a, b, width, step ) {
            if ( !map.has( key ) ) map.set( key, { width, list: [] } );
            const entry = map.get( key );
            entry.width = Math.min( entry.width, width );
            Object.assign( step, { lo: Math.min( a, b ), hi: Math.max( a, b ), route, offset: 0 } );
            entry.list.push( step );
            route.legs.push( step );
        }
        routes.forEach( ( route ) => {
            const a = boxes[ route.from ];
            const b = boxes[ route.to ];
            const ra = rowOf.get( route.from );
            const rb = rowOf.get( route.to );
            const ax = a.x + a.w / 2;
            const bx = b.x + b.w / 2;
            route.legs = [];
            if ( ra === rb ) {
                const row = rows[ ra ].ids;
                const ia = row.indexOf( route.from );
                const ib = row.indexOf( route.to );
                if ( Math.abs( ia - ib ) === 1 ) {
                    route.direct = ia < ib ? [ 'right', 'left' ] : [ 'left', 'right' ];
                    return;
                }
                // Same row, not neighbours: along the corridor below the row.
                route.sides = [ 'bottom', 'bottom' ];
                leg( route, hSegments, ra + 1, ax, bx, corridorWidth( ra + 1 ), {
                    h: ra + 1,
                    from: ax,
                    to: bx,
                } );
                return;
            }
            const down = rb > ra;
            route.sides = down ? [ 'bottom', 'top' ] : [ 'top', 'bottom' ];
            let c = down ? ra + 1 : ra;
            let x = ax;
            // Walk through the rows between source and target, one corridor and one passage at a time.
            for ( let r = down ? ra + 1 : ra - 1; down ? r < rb : r > rb; r += down ? 1 : -1 ) {
                const options = passages( r );
                let pick = null;
                let cost = Infinity;
                options.forEach( ( p ) => {
                    const d = Math.abs( p.x - x ) + Math.abs( p.x - bx );
                    if ( d < cost - 1e-9 ) {
                        cost = d;
                        pick = p;
                    }
                } );
                leg( route, hSegments, c, x, pick.x, corridorWidth( c ), {
                    h: c,
                    from: x,
                    to: pick.x,
                } );
                const next = down ? c + 1 : c - 1;
                // A leg reaches halfway into the corridors on either side, so its lane is shared with every leg in the same
                // column, whatever the row: the side margins line up across all rows.
                leg(
                    route,
                    vSegments,
                    pick.x.toFixed( 3 ),
                    corridorY( c ),
                    corridorY( next ),
                    pick.width,
                    { x: pick.x, from: c, to: next },
                );
                x = pick.x;
                c = next;
            }
            leg( route, hSegments, c, x, bx, corridorWidth( c ), { h: c, from: x, to: bx } );
        } );
        assignLanes( hSegments, unit );
        assignLanes( vSegments, unit );
        placeRoutePorts( routes, boxes, rowOf, unit );
        routes.forEach( ( route ) => {
            const s = route.startPort;
            const e = route.endPort;
            const points = [ s[ 0 ], s[ 1 ] ];
            if ( route.direct ) {
                const y = ( s[ 1 ] + e[ 1 ] ) / 2;
                points.push( s[ 0 ], y, e[ 0 ], y );
            } else {
                let x = s[ 0 ];
                let y0 = null;
                route.legs.forEach( ( leg ) => {
                    if ( leg.h !== undefined ) {
                        y0 = corridorY( leg.h ) + leg.offset;
                        points.push( x, y0 );
                    } else {
                        x = leg.x + leg.offset;
                        points.push( x, y0 );
                    }
                } );
                points.push( e[ 0 ], y0 );
            }
            points.push( e[ 0 ], e[ 1 ] );
            route.points = simplify( points );
            route.radius = RADIUS * unit;
            delete route.startPort;
            delete route.endPort;
            delete route.legs;
            delete route.sides;
            delete route.direct;
        } );
    }

    // Drop repeated and collinear points from an orthogonal polyline.
    // Greedy interval coloring assigns separate tracks to overlapping routes.
    function assignLanes( map, unit ) {
        map.forEach( ( entry ) => {
            const tracks = [];
            let resting = 0;
            [ true, false ].forEach( ( rest ) => {
                entry.list
                    .filter( ( item ) => !!item.route.rest === rest )
                    .sort( ( p, q ) => p.lo - q.lo || q.route.weight - p.route.weight )
                    .forEach( ( item ) => {
                        let track = tracks.find( ( t ) =>
                            t.every(
                                ( o ) =>
                                    o.hi <= item.lo - LANE * unit || o.lo >= item.hi + LANE * unit,
                            ),
                        );
                        if ( !track ) {
                            track = [];
                            tracks.push( track );
                        }
                        track.push( item );
                        item.track = tracks.indexOf( track );
                    } );
                if ( rest ) resting = tracks.length;
            } );
            const count = tracks.length;
            const spacing = Math.min( LANE * unit, ( entry.width * 0.85 ) / Math.max( count, 1 ) );
            const slots = [];
            const taken = [];
            // Resting tracks at evenly spread slots, the rest in the free slots left to right.
            for ( let t = 0; t < resting; t++ ) {
                slots[ t ] = Math.round( ( ( t + 0.5 ) * count ) / resting - 0.5 );
                taken[ slots[ t ] ] = true;
            }
            for ( let t = resting, free = 0; t < count; t++ ) {
                while ( taken[ free ] ) free++;
                slots[ t ] = free;
                taken[ free ] = true;
            }
            entry.list.forEach( ( item ) => {
                item.offset = ( slots[ item.track ] - ( count - 1 ) / 2 ) * spacing;
            } );
        } );
    }

    function pointOnSide( box, side, fraction ) {
        switch ( side ) {
            case 'top':
                return [ box.x + box.w * fraction, box.y ];
            case 'bottom':
                return [ box.x + box.w * fraction, box.y + box.h ];
            case 'left':
                return [ box.x, box.y + box.h * fraction ];
            default:
                return [ box.x + box.w, box.y + box.h * fraction ];
        }
    }

    function placeRoutePorts( routes, boxes, rowOf, unit ) {
        // Ports: spread over the middle of each side, ordered by where each route goes next.
        const ports = new Map();
        routes.forEach( ( route ) => {
            const a = boxes[ route.from ];
            const b = boxes[ route.to ];
            const s = route.direct || route.sides;
            const legs = route.legs;
            const nextA = route.direct ? b.y + b.h / 2 : legs.length ? legs[ 0 ].to : 0;
            const nextB = route.direct
                ? a.y + a.h / 2
                : legs.length
                  ? legs[ legs.length - 1 ].from
                  : 0;
            [
                [ route.from, s[ 0 ], nextA, 0 ],
                [ route.to, s[ 1 ], nextB, 1 ],
            ].forEach( ( end ) => {
                const key = end[ 0 ] + '\u0000' + end[ 1 ];
                if ( !ports.has( key ) ) ports.set( key, [] );
                ports.get( key ).push( { route, end: end[ 3 ], toward: end[ 2 ] } );
            } );
        } );
        ports.forEach( ( list, key ) => {
            const parts = key.split( '\u0000' );
            const box = boxes[ parts[ 0 ] ];
            const side = parts[ 1 ];
            list.sort(
                ( p, q ) =>
                    p.toward - q.toward ||
                    byKey( p.route.from + p.route.to, q.route.from + q.route.to ),
            );
            list.forEach( ( slot, i ) => {
                const t = PORT_EDGE + ( PORT_SPREAD * ( i + 1 ) ) / ( list.length + 1 );
                slot.route[ slot.end ? 'endPort' : 'startPort' ] = pointOnSide( box, side, t );
            } );
        } );
        // Boxes above and below a corridor spread their ports independently, so a port on one could meet a port on the
        // other across it, and the two stubs would read as one line. Each corridor's ports keep a lane apart, inside their
        // own faces: one sweep pushes right, a second pulls back from the faces' ends. A route's own two ends may meet, and
        // the route runs straight across.
        const facing = new Map();
        ports.forEach( ( list, key ) => {
            const parts = key.split( '\u0000' );
            const box = boxes[ parts[ 0 ] ];
            const side = parts[ 1 ];
            if ( side !== 'top' && side !== 'bottom' ) return;
            const corridor = rowOf.get( parts[ 0 ] ) + ( side === 'bottom' ? 1 : 0 );
            if ( !facing.has( corridor ) ) facing.set( corridor, [] );
            list.forEach( ( slot ) => {
                facing.get( corridor ).push( {
                    point: slot.route[ slot.end ? 'endPort' : 'startPort' ],
                    route: slot.route,
                    lo: box.x + box.w * 0.1,
                    hi: box.x + box.w * 0.9,
                } );
            } );
        } );
        facing.forEach( ( items ) => {
            items.sort( ( p, q ) => p.point[ 0 ] - q.point[ 0 ] );
            const apart = ( p, q ) => ( p.route === q.route ? 0 : LANE * unit );
            for ( let i = 1; i < items.length; i++ ) {
                items[ i ].point[ 0 ] = Math.min(
                    items[ i ].hi,
                    Math.max(
                        items[ i ].point[ 0 ],
                        items[ i - 1 ].point[ 0 ] + apart( items[ i - 1 ], items[ i ] ),
                    ),
                );
            }
            for ( let i = items.length - 2; i >= 0; i-- ) {
                items[ i ].point[ 0 ] = Math.max(
                    items[ i ].lo,
                    Math.min(
                        items[ i ].point[ 0 ],
                        items[ i + 1 ].point[ 0 ] - apart( items[ i ], items[ i + 1 ] ),
                    ),
                );
            }
        } );
    }

    function simplify( points ) {
        const out = [];
        for ( let i = 0; i < points.length; i += 2 ) {
            const n = out.length;
            if (
                n >= 2 &&
                Math.abs( out[ n - 2 ] - points[ i ] ) < 1e-6 &&
                Math.abs( out[ n - 1 ] - points[ i + 1 ] ) < 1e-6
            )
                continue;
            if ( n >= 4 ) {
                const ax = out[ n - 4 ];
                const ay = out[ n - 3 ];
                const bx = out[ n - 2 ];
                const by = out[ n - 1 ];
                if (
                    ( Math.abs( ax - bx ) < 1e-6 && Math.abs( bx - points[ i ] ) < 1e-6 ) ||
                    ( Math.abs( ay - by ) < 1e-6 && Math.abs( by - points[ i + 1 ] ) < 1e-6 )
                ) {
                    out[ n - 2 ] = points[ i ];
                    out[ n - 1 ] = points[ i + 1 ];
                    continue;
                }
            }
            out.push( points[ i ], points[ i + 1 ] );
        }
        return out;
    }

    // A view's links implied by others show only around a selected result, so they are routed the
    // first time `implied` is read. Out here, the getter keeps alive only what routing them needs,
    // not the scratch state of the layout that made the view.
    function routeImpliedWhenRead( view, cards, implied, area ) {
        let routes = null;
        Object.defineProperty( view, 'implied', {
            enumerable: true,
            get: () => routes || ( routes = bundleEdges( cards, implied, area, true ) ),
        } );
        return view;
    }

    // Tarjan's iterative traversal numbers components in reverse topological order.
    function stronglyConnectedComponents( after ) {
        const n = after.length;
        let index = 0;
        const stack = [];
        const onStack = new Array( n ).fill( false );
        const lowLink = new Array( n );
        const discoveryIndex = new Array( n ).fill( -1 );
        const component = new Array( n ).fill( -1 );
        const components = [];
        for ( let root = 0; root < n; root++ ) {
            if ( discoveryIndex[ root ] >= 0 ) continue;
            const work = [ [ root, 0 ] ];
            discoveryIndex[ root ] = lowLink[ root ] = index++;
            stack.push( root );
            onStack[ root ] = true;
            while ( work.length ) {
                const frame = work[ work.length - 1 ];
                const vertex = frame[ 0 ];
                if ( frame[ 1 ] < after[ vertex ].length ) {
                    const neighbor = after[ vertex ][ frame[ 1 ]++ ];
                    if ( discoveryIndex[ neighbor ] < 0 ) {
                        discoveryIndex[ neighbor ] = lowLink[ neighbor ] = index++;
                        stack.push( neighbor );
                        onStack[ neighbor ] = true;
                        work.push( [ neighbor, 0 ] );
                    } else if ( onStack[ neighbor ] )
                        lowLink[ vertex ] = Math.min( lowLink[ vertex ], discoveryIndex[ neighbor ] );
                    continue;
                }
                work.pop();
                if ( work.length )
                    lowLink[ work[ work.length - 1 ][ 0 ] ] = Math.min(
                        lowLink[ work[ work.length - 1 ][ 0 ] ],
                        lowLink[ vertex ],
                    );
                if ( lowLink[ vertex ] === discoveryIndex[ vertex ] ) {
                    const members = [];
                    let member;
                    do {
                        member = stack.pop();
                        onStack[ member ] = false;
                        component[ member ] = components.length;
                        members.push( member );
                    } while ( member !== vertex );
                    components.push( members.sort( ( a, b ) => a - b ) );
                }
            }
        }
        return { component, components };
    }

    // The result view inside a part, in the explorer's style: prerequisites above their users, each
    // cycle condensed into one layer, links implied by others hidden at rest and kept for selection.
    // Cards keep one size (CARD_W by CARD_H at the zoom where the part is fitted, or smaller when
    // many share the box) and sit in rows of at most `cols`, chosen to fill the box best. Links to
    // results outside the part become per-card stub counts. Returns {cards, routes, implied, stubs}.
    const CARD_W = 200;
    const CARD_H = 64;
    const COL_GAP = 24;
    const ROW_GAP = 40;
    function layoutCommunity( results, resultEdges, boundaryEdges, ownBox ) {
        // An own box beside other children keeps its band for its title.
        const box = ownBox.band ? Object.assign( contentOf( ownBox ), { unit: ownBox.unit } ) : ownBox;
        const ids = results.map( ( result ) => result.id );
        const at = new Map();
        ids.forEach( ( id, index ) => {
            at.set( id, index );
        } );
        const n = ids.length;
        const after = ids.map( () => [] );
        const links = [];
        ( resultEdges || [] ).forEach( ( edge ) => {
            const user = at.get( edge[ 0 ] );
            const used = at.get( edge[ 1 ] );
            if ( user === undefined || used === undefined || user === used ) return;
            after[ used ].push( user );
            links.push( edge );
        } );
        const { component, components } = stronglyConnectedComponents( after );
        // Layers by longest path from the prerequisites; Tarjan's numbering is reverse topological.
        const count = components.length;
        const layer = new Array( count ).fill( 0 );
        const next = components.map( () => new Set() );
        for ( let v = 0; v < n; v++ )
            after[ v ].forEach( ( u ) => {
                if ( component[ u ] !== component[ v ] ) next[ component[ v ] ].add( component[ u ] );
            } );
        for ( let c = count - 1; c >= 0; c-- )
            next[ c ].forEach( ( d ) => {
                layer[ d ] = Math.max( layer[ d ], layer[ c ] + 1 );
            } );
        // Transitive reduction between components: keep c -> d unless d is reached another way.
        const reach = components.map( () => new Set() );
        const kept = components.map( () => new Set() );
        for ( let c = 0; c < count; c++ ) {
            const targets = Array.from( next[ c ] ).sort( ( a, b ) => layer[ a ] - layer[ b ] || b - a );
            targets.forEach( ( d ) => {
                if ( !reach[ c ].has( d ) ) kept[ c ].add( d );
                reach[ c ].add( d );
                reach[ d ].forEach( ( e ) => {
                    reach[ c ].add( e );
                } );
            } );
        }
        // Rows: each layer's components in payload order, a cycle's members side by side, wrapped at
        // cols without splitting a cycle that fits one row; then barycentre sweeps.
        let byLayer = [];
        for ( let c = count - 1; c >= 0; c-- ) {
            if ( !byLayer[ layer[ c ] ] ) byLayer[ layer[ c ] ] = [];
            byLayer[ layer[ c ] ].push( components[ c ] );
        }
        byLayer = byLayer.filter( Boolean ).map( ( list ) => list.sort( ( a, b ) => a[ 0 ] - b[ 0 ] ) );
        // Layered rows keep every layer on rows of its own; folded rows flow the same reading order
        // into rows like text, for a deep map in a wide box. Layered wins unless folding fits a
        // quarter better.
        function layered( cols ) {
            const rows = [];
            byLayer.forEach( ( list ) => {
                let row = [];
                list.forEach( ( members ) => {
                    if (
                        row.length &&
                        row.length + members.length > cols &&
                        members.length <= cols
                    ) {
                        rows.push( row );
                        row = [];
                    }
                    members.forEach( ( member ) => {
                        if ( row.length === cols ) {
                            rows.push( row );
                            row = [];
                        }
                        row.push( member );
                    } );
                } );
                if ( row.length ) rows.push( row );
            } );
            return rows;
        }
        const reading = [].concat.apply(
            [],
            byLayer.map( ( list ) => [].concat.apply( [], list ) ),
        );
        function folded( cols ) {
            const rows = [];
            for ( let k = 0; k < reading.length; k += cols ) rows.push( reading.slice( k, k + cols ) );
            return rows;
        }
        let best = null;
        for ( let cols = 1; cols <= Math.max( 1, Math.min( n, 12 ) ); cols++ ) {
            [
                [ layered( cols ), 1.25, false ],
                [ folded( cols ), 1, true ],
            ].forEach( ( candidate ) => {
                const rows = candidate[ 0 ];
                const width = cols * CARD_W + ( cols - 1 ) * COL_GAP;
                const height = rows.length * CARD_H + ( rows.length - 1 ) * ROW_GAP + 2 * PAD;
                const fit = Math.min( box.w / ( width + 2 * PAD ), box.h / height );
                const score = fit * candidate[ 1 ];
                if ( !best || score > best.score + 1e-9 )
                    best = { cols, rows, width, height, fit, score, fold: candidate[ 2 ] };
            } );
        }
        const rowsOf = best.rows;
        const rowOf = new Array( n );
        const slot = new Array( n );
        rowsOf.forEach( ( row, r ) => {
            row.forEach( ( member, k ) => {
                rowOf[ member ] = r;
                slot[ member ] = k;
            } );
        } );
        // Direct links run inside a cycle or survive the reduction; the others are implied by them.
        const direct = [];
        const implied = [];
        links.forEach( ( edge ) => {
            const cu = component[ at.get( edge[ 0 ] ) ];
            const cv = component[ at.get( edge[ 1 ] ) ];
            ( cu === cv || kept[ cv ].has( cu ) ? direct : implied ).push( edge );
        } );
        const shown = direct.map( ( edge ) => [ at.get( edge[ 1 ] ), at.get( edge[ 0 ] ) ] );
        for ( let sweep = 0; sweep < ( best.fold ? 0 : 4 ); sweep++ ) {
            const downward = sweep % 2 === 0;
            for (
                let r = downward ? 1 : rowsOf.length - 2;
                downward ? r < rowsOf.length : r >= 0;
                r += downward ? 1 : -1
            ) {
                const row = rowsOf[ r ];
                const centre = new Map();
                row.forEach( ( member ) => {
                    const near = shown
                        .filter( ( pair ) =>
                            downward
                                ? pair[ 1 ] === member && rowOf[ pair[ 0 ] ] < r
                                : pair[ 0 ] === member && rowOf[ pair[ 1 ] ] > r,
                        )
                        .map( ( pair ) => slot[ downward ? pair[ 0 ] : pair[ 1 ] ] );
                    centre.set(
                        member,
                        near.length ? near.reduce( ( a, b ) => a + b, 0 ) / near.length : slot[ member ],
                    );
                } );
                row.sort( ( a, b ) => centre.get( a ) - centre.get( b ) || a - b );
                row.forEach( ( member, k ) => {
                    slot[ member ] = k;
                } );
            }
        }
        // Scale to the box, never past the size cards have when the part is fitted to the stage.
        const scale = Math.min( best.fit, box.unit );
        const x0 = box.x + ( box.w - ( best.width + 2 * PAD ) * scale ) / 2 + PAD * scale;
        const y0 = box.y + PAD * scale;
        const cards = {};
        rowsOf.forEach( ( row, r ) => {
            const indent = ( ( best.cols - row.length ) * ( CARD_W + COL_GAP ) ) / 2;
            row.forEach( ( member, k ) => {
                cards[ ids[ member ] ] = {
                    x: x0 + ( indent + k * ( CARD_W + COL_GAP ) ) * scale,
                    y: y0 + r * ( CARD_H + ROW_GAP ) * scale,
                    w: CARD_W * scale,
                    h: CARD_H * scale,
                    unit: scale,
                    row: r,
                };
            } );
        } );
        const area = {
            x: x0,
            y: y0,
            w: best.width * scale,
            h: ( rowsOf.length * CARD_H + ( rowsOf.length - 1 ) * ROW_GAP ) * scale,
        };
        // Every result route shows: the reduction already chose them.
        const routes = bundleEdges( cards, direct, area, true );
        const stubs = {};
        ( boundaryEdges || [] ).forEach( ( edge ) => {
            const inside = at.has( edge[ 0 ] ) ? edge[ 0 ] : at.has( edge[ 1 ] ) ? edge[ 1 ] : null;
            if ( inside === null || ( at.has( edge[ 0 ] ) && at.has( edge[ 1 ] ) ) ) return;
            const entry = stubs[ inside ] || ( stubs[ inside ] = { uses: 0, usedBy: 0 } );
            if ( inside === edge[ 0 ] ) entry.uses++;
            else entry.usedBy++;
        } );
        return routeImpliedWhenRead(
            { cards, routes, stubs, fold: best.fold },
            cards,
            implied,
            area,
        );
    }

    // Labels for the boxes on screen at this camera. A box at least MIN_W wide whose band holds a title
    // line gets a full label; one at least COMPACT_W wide gets a compact one (13 px lines);
    // deeper boxes gain theirs as the camera closes in. A box whose band is still too thin, but whose
    // height has room for the line, gets it as an overlay over its top. An overlay covers the top of
    // its box's content, so a descendant's label under it moves just below it, or goes when its box
    // has no room there. A box running above the stage's top (`stage.top`, below whatever the page
    // pins there) keeps its title in view there, as an overlay, while the box has room for it, unless
    // it holds the stage's centre or is the pinned part (`stage.pinned`) or around it. Labels come shallowest first. A box in `closed` (an object keyed by id) shows nothing inside, so its
    // title may wrap down the whole box: `lines` is the most it can take.
    function placeLabels( boxes, camera, stage, closed ) {
        const labels = [];
        const placed = {};
        const top = stage.top || 0;
        const pinned = {};
        for ( let at = stage.pinned; at && boxes[ at ]; at = boxes[ at ].parent ) pinned[ at ] = true;
        Object.keys( boxes )
            .sort( ( a, b ) => ( boxes[ a ].depth || 0 ) - ( boxes[ b ].depth || 0 ) || byKey( a, b ) )
            .forEach( ( id ) => {
                const box = boxes[ id ];
                const x = ( box.x - camera.x ) * camera.z;
                const y = ( box.y - camera.y ) * camera.z;
                const w = box.w * camera.z;
                const h = box.h * camera.z;
                const band = box.band * box.unit * camera.z;
                const pad = box.pad * box.unit * camera.z;
                if ( x >= stage.w || y >= stage.h || x + w <= 0 || y + h <= top || !box.band ) return;
                const compact = w < 0.9 * MIN_W;
                const need = compact ? COMPACT_BAND : 0.9 * LABEL_BAND;
                if ( w < COMPACT_W ) return;
                const inBand = band >= need;
                if ( !inBand && h < ( compact ? COMPACT_BAND : LABEL_BAND ) ) return;
                // How many lines the title takes in a band `b` tall, and whether the results line shows under it.
                function fill( b ) {
                    return {
                        lines: !compact && box.band === BAND2 && b >= 0.9 * BAND2 ? 2 : 1,
                        detail:
                            !compact && inBand && Math.min( b, h ) >= 0.9 * BAND ? 'meta' : 'title',
                    };
                }
                const label = Object.assign(
                    {
                        id,
                        x: x + pad,
                        y,
                        w: w - 2 * pad,
                        band: inBand ? band : need,
                        overlay: !inBand,
                        compact,
                    },
                    fill( band ),
                );
                // The title as an overlay at `at`, when the box has room for it there.
                function moveTo( at ) {
                    if ( at + need > y + h ) return false;
                    Object.assign( label, {
                        y: at,
                        band: need,
                        overlay: true,
                        lines: 1,
                        detail: 'title',
                        held: false,
                    } );
                    return true;
                }
                // A title held at the stage's top keeps its band's height, up to BAND2, and its lines and results line, while the
                // box has room, and gives them up as the box leaves, so the page draws it as in its band until the box is going.
                function hold( at ) {
                    if ( !moveTo( at ) ) return false;
                    if ( inBand && !compact )
                        Object.assign(
                            label,
                            fill( ( label.band = Math.max( need, Math.min( band, BAND2, y + h - at ) ) ) ),
                        );
                    label.held = true;
                    return true;
                }
                // The pinned part, the parts around it and the box around the stage's centre hold the view, which the page's trail
                // and pinned title name, so only the boxes beside it keep their titles at the top.
                const around =
                    pinned[ id ] ||
                    ( x <= stage.w / 2 &&
                        x + w >= stage.w / 2 &&
                        y <= stage.h / 2 &&
                        y + h >= stage.h / 2 );
                if ( y < top && !around && !hold( top ) ) return;
                // Outermost first, so a title moved below one cover is then checked against the covers inside it.
                const chain = [];
                for ( let up = box.parent; up && boxes[ up ]; up = boxes[ up ].parent ) chain.unshift( up );
                for ( let i = 0; i < chain.length; i++ ) {
                    const cover = placed[ chain[ i ] ];
                    // An in-band label sits above its box's content, so only an overlay can cover a descendant.
                    if ( !cover || !cover.overlay ) continue;
                    const bottom = cover.y + cover.band;
                    if (
                        label.y >= bottom ||
                        label.y + label.band <= cover.y ||
                        label.x >= cover.x + cover.w ||
                        label.x + label.w <= cover.x
                    )
                        continue;
                    if ( !moveTo( bottom ) ) return;
                }
                // The first title line's baseline, where the page draws it.
                label.baseline = label.y + Math.min( 30, label.band / 2 + ( compact ? 5 : 6 ) );
                if ( closed && closed[ id ] ) {
                    // The details follow the last line, and a line's descent stays inside the box.
                    const first = label.baseline - label.y + ( compact ? 4 : 5 );
                    const room =
                        y + h - pad - label.y - ( label.detail === 'meta' ? DETAIL_LINE : 0 );
                    label.lines = Math.max(
                        label.lines,
                        1 + Math.floor( ( room - first ) / ( compact ? COMPACT_LINE : LINE ) ),
                    );
                }
                labels.push( label );
                placed[ id ] = label;
            } );
        return labels;
    }

    // Local graphs are packed in columns. Route in the transposed picture so a
    // connection crossing several columns stays between their cards.
    function routeColumns( routes, boxes ) {
        const entries = Object.entries( boxes );
        if ( !entries.length || !routes.length ) return [];

        // Transpose the card geometry so the row router can work down the columns.
        const columns = [ ...new Set( entries.map( ( [ , box ] ) => box.x ) ) ].sort(
            ( left, right ) => left - right,
        );
        const rowAt = new Map( columns.map( ( position, index ) => [ position, index ] ) );
        const flipped = {};
        let left = Infinity;
        let top = Infinity;
        let right = -Infinity;
        let bottom = -Infinity;
        for ( const [ id, box ] of entries ) {
            flipped[ id ] = {
                x: box.y,
                y: box.x,
                w: box.h,
                h: box.w,
                unit: 1,
                row: rowAt.get( box.x ),
            };
            left = Math.min( left, box.y );
            top = Math.min( top, box.x );
            right = Math.max( right, box.y + box.h );
            bottom = Math.max( bottom, box.x + box.w );
        }
        const planned = routes.map( ( route ) => ( { weight: 1, ...route } ) );
        routeThroughGaps( planned, flipped, {
            x: left,
            y: top,
            w: right - left,
            h: bottom - top,
            margin: 80,
            localEnds: true,
        } );
        for ( const { points } of planned ) {
            for ( let index = 0; index < points.length; index += 2 ) {
                [ points[ index ], points[ index + 1 ] ] = [ points[ index + 1 ], points[ index ] ];
            }
        }
        return planned;
    }

    // How long a box's side must be for `count` routes' ends on it to be `gap` apart. The facing sweep can move an end up
    // to a lane toward another route's end across the gap, so the ends are spread a lane wider.
    function sideFor( count, gap ) {
        return ( ( gap + LANE ) * ( count + 1 ) ) / PORT_SPREAD;
    }

    // The camera that fits a box to the stage, centred.
    function fitCamera( box, stage ) {
        const z = Math.min( stage.w / box.w, stage.h / box.h );
        return {
            x: box.x + box.w / 2 - stage.w / 2 / z,
            y: box.y + box.h / 2 - stage.h / 2 / z,
            z,
        };
    }

    // The camera for opening a part: its content fitted to the stage, or up to twice as close when
    // most of its children would be too small to label there. Closer in, the view starts at the
    // content's top-left, where reading starts, leaving TITLE_ROOM pixels above it for the page to
    // pin the part's title, since the band itself has scrolled off.
    const TITLE_ROOM = 44;
    function focusCamera( box, children, stage ) {
        const content = contentOf( box );
        const fit = fitCamera( content, stage );
        const needs = [];
        for ( const id in children ) {
            const child = children[ id ];
            if ( child.band )
                needs.push(
                    Math.max(
                        ( 0.9 * MIN_W ) / child.w,
                        ( 0.9 * LABEL_BAND ) / ( child.band * child.unit ),
                    ),
                );
        }
        needs.sort( ( a, b ) => a - b );
        const z = Math.min( needs.length ? needs[ Math.floor( needs.length / 2 ) ] : 0, 2 * fit.z );
        if ( z <= fit.z ) return fit;
        return { x: content.x - PAD / z, y: content.y - TITLE_ROOM / z, z };
    }

    const api = {
        packLevels,
        packPart,
        bundleEdges,
        layoutCommunity,
        placeLabels,
        fitCamera,
        focusCamera,
        contentOf,
        dependencyOrder,
        routeColumns,
        sideFor,
        constants: { BAND, GAP, MIN_W, MIN_H, LINE, COMPACT_LINE, TITLE_EM, TITLE_ROOM },
    };
    window.AutoformMapLayout = api;
} )();
