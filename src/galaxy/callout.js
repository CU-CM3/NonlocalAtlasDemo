import { clamp } from './layout.js';

// A phone can leave only one free strip for a preview, directly beyond
// another building. Slide the leader along the card to keep its target
// unambiguous. Only consider edges that face the original point.
function leaderEnd( anchor, spot, w, h, obstacles ) {
    const { x, y } = anchor;
    const u = clamp( x, spot.x - w, spot.x + w );
    const v = clamp( y, spot.y - h, spot.y + h );
    let end = { endX: u, endY: v };
    if ( !anchor.edges ) return end;
    let best = Infinity;
    function check( endX, endY ) {
        const dx = endX - x,
            dy = endY - y;
        const span = dx * dx + dy * dy;
        let cost = Math.sqrt( span );
        if ( cost >= best ) return;
        for ( const item of obstacles ) {
            const a = item.x - x,
                b = item.y - y;
            const t = clamp( ( a * dx + b * dy ) / span, 0, 1 );
            const sx = a - dx * t,
                sy = b - dy * t;
            if ( item.r != null ) {
                if ( a * a + b * b < 1 ) continue;
                if ( sx * sx + sy * sy < ( item.r + 2 ) ** 2 )
                    cost += item.center ? 1200 : item.r < 6 ? 18 : 220;
            } else if ( Math.abs( sx ) <= item.w / 2 + 1 && Math.abs( sy ) <= item.h / 2 + 1 ) {
                cost += 90;
            }
        }
        if ( cost >= best ) return;
        best = cost;
        end = { endX, endY };
    }
    check( u, v );
    for ( let i = -4; i <= 4; i++ ) {
        if ( y !== v ) check( spot.x + ( ( w - 6 ) * i ) / 4, v );
        if ( x !== u ) check( u, spot.y + ( ( h - 6 ) * i ) / 4 );
    }
    return end;
}

// Use screen coordinates for all labels, including the projected points of
// tilted orbits. Always protect the trigger. Prefer a short leader and avoid
// covers over stars, captions, other planets and route controls in that order.
export function placeCallout( layout, anchor, size, obstacles, maxCost = Infinity ) {
    const { width, height } = layout;
    const { x, y, r } = anchor;
    const w = size.width / 2,
        h = size.height / 2;
    const margin = size.height < 80 ? 4 : 9;
    if (
        !w ||
        !h ||
        width < size.width + 2 * margin ||
        height < size.height + 2 * margin ||
        x < 0 ||
        x > width ||
        y < 0 ||
        y > height
    )
        return;
    let best,
        score = maxCost;
    // On a phone the space between two buildings can be narrower than
    // the passage. Try the screen edges before covering either endpoint.
    const across = [ 1, -1, 0, 1.62, -1.62 ];
    const down = [ -1, 1, 0, 1.62, -1.62 ];
    if ( anchor.edges ) {
        across.push( width, -width );
        down.push( height, -height );
        // A narrow gap between two buildings can fit the card but leave
        // little room for its leader. Try the shortest safe leader too.
        const shortX = ( w + r + 7 ) / ( w + r + 26 );
        const shortY = ( h + r + 7 ) / ( h + r + 19 );
        across.push( shortX, -shortX );
        down.push( shortY, -shortY );
        // A paper may have links in every direction. Check the gaps between
        // the usual candidates before covering an arrow or a linked planet.
        if ( anchor.planet ) {
            for ( let u = w + margin + 24; u < width - w - margin; u += 24 )
                across.push( ( u - x ) / ( w + r + 26 ) );
            for ( let v = h + margin + 24; v < height - h - margin; v += 24 )
                down.push( ( v - y ) / ( h + r + 19 ) );
        }
    }
    for ( const dx of across ) {
        for ( const dy of down ) {
            if ( !dx && !dy ) continue;
            const u = clamp( x + dx * ( w + r + 26 ), w + margin, width - w - margin );
            const v = clamp( y + dy * ( h + r + 19 ), h + margin, height - h - margin );
            const gapX = Math.abs( x - u ) - w;
            const gapY = Math.abs( y - v ) - h;
            const gap = Math.hypot( Math.max( gapX, 0 ), Math.max( gapY, 0 ) );
            if ( !anchor.detached && gap < r + 6 ) continue;
            let cost = gap + Math.hypot( u - x, v - y ) * 0.18;
            // No leader connects an off-screen building to this card.
            // Prefer the clear edge, even if it is farther from the list.
            if ( anchor.detached ) cost *= 0.025;
            for ( const item of obstacles ) {
                if ( cost >= score ) break;
                const a = Math.abs( item.x - u ) - w,
                    b = Math.abs( item.y - v ) - h;
                if ( item.r != null ) {
                    if ( a >= item.r + 6 || b >= item.r + 6 ) continue;
                    // An arrow matters more than the edge of a planet, but
                    // less than its center. Keep the direction readable.
                    if ( item.arrow && a < 7 && b < 7 ) cost += 3 * ( width + height );
                    const overlap = item.r + 6 - Math.hypot( Math.max( 0, a ), Math.max( 0, b ) );
                    if ( overlap > 0 ) {
                        if ( item.center && anchor.edges ) {
                            // If all positions clip an endpoint, protect
                            // its center before the rest of its footprint.
                            const covered = a < 0 && b < 0;
                            cost += ( covered ? 4 : 2 ) * ( width + height ) + 12 * overlap;
                        }
                        cost += ( item.system || item.center ? 560 : 62 ) + overlap;
                    }
                } else if ( a < item.w / 2 + 4 && b < item.h / 2 + 4 ) {
                    if ( item.center && anchor.edges ) cost += 560;
                    cost += !item.body ? 46 : item.body.key === anchor.key ? 500 : 120;
                }
            }
            if ( cost >= score ) continue;
            score = cost;
            best = { x: u, y: v };
        }
    }
    if ( !best || anchor.detached ) return best;
    const { endX, endY } = leaderEnd( anchor, best, w, h, obstacles );
    const dx = endX - x,
        dy = endY - y;
    const t = ( r + 2 ) / Math.hypot( dx, dy );
    return {
        ...best,
        startX: x + dx * t,
        startY: y + dy * t,
        endX,
        endY,
    };
}
