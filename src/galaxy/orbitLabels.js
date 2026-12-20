import { fits } from './annotations.js';
import { project } from './layout.js';
import { orbitRoof } from './orbitMentions.js';
import { buildingCaption } from './resultLabels.js';

export function compassBox( { width, height } ) {
    // Keep the whole control outside the planet, including foundations
    // near the limb. A change of orientation must not move the button.
    const span = Math.min( width, height );
    const reach = span * 0.43 + Math.max( 14, span * 0.06 );
    for ( const [ w, h, edge, mode ] of [
        [ 154, 74, 17, 'wide' ],
        [ 70, 79, 10, 'medium' ],
        [ 55, 57, 6, 'small' ],
        [ 44, 45, 5, 'mini' ],
        [ 35, 35, 4, 'icon' ],
    ] ) {
        const gap = Math.hypot(
            Math.max( 0, width / 2 - w - edge ),
            Math.max( 0, height / 2 - h - edge ),
        );
        if ( gap >= reach || mode === 'icon' )
            return { x: edge + w / 2, y: edge + h / 2, w, h, mode };
    }
}

// The selected plot is on the middle meridian. Its lower edge is the
// projected base plus the visible part of the foundation towards the eye.
export function inspectionFrame( layout, pose, pin ) {
    const tower = pin.site.building.shape === 'tower';
    const roof = tower ? 2.5 : pin.site.section === 'numerical' ? 1.63 : 1.33;
    const tip = pin.normal.map( ( n, i ) => pin.position[ i ] + n * pin.size * roof );
    const base = project( pin.position, layout, pose );
    const top = pin.y - project( tip, layout, pose ).y + ( tower ? 0.12 : 0.49 ) * pin.r;
    const bottom = base.y - pin.y + Math.max( 0.24, pin.cosine ) * pin.r;
    return { top: Math.max( pin.r, top ) + 2, bottom: Math.max( pin.r, bottom ) + 2 };
}

// A label belongs to its own foundation. Keep both the pin and the roof
// of the next building clear, including above and below the horizon.
export function orbitLabels( layout, pose, pins, compass, selected, obstacles = [] ) {
    const tiny = Math.min( layout.width, layout.height ) < 260;
    const taken = [ ...obstacles ];
    if ( compass ) taken.push( compass );
    for ( const p of pins ) {
        const height = p.site.building.shape === 'tower' ? 2.15 : 1.21;
        const top = p.normal.map( ( n, i ) => p.position[ i ] + n * p.size * height );
        taken.push(
            { plot: p, x: p.x, y: p.y, r: Math.max( 12, p.r ) + 1 },
            { plot: p, ...project( top, layout, pose ), r: p.r * 0.62 },
        );
    }

    const tags = {};
    const rank = ( p ) => ( p.key === selected ? Infinity : p.z );
    for ( const pin of [ ...pins ].sort( ( a, b ) => rank( b ) - rank( a ) ) ) {
        if ( pose.follows && pin.key !== selected ) continue;
        const side = pin.x >= layout.width / 2 ? 1 : -1;
        const regular = { w: 26 + pin.key.length * 8, h: 21 };
        const compact = { w: 6 + pin.key.length * 7, h: 16, compact: true };
        const sizes = tiny && !pose.follows ? [ compact ] : [ regular, compact ];
        const r = Math.max( 12, pin.r ) + 1;
        let candidate;
        for ( const format of sizes ) {
            const x = ( r + format.w / 2 + 1 ) * side;
            const y = ( pin.frame?.bottom || r ) + format.h / 2 + 1;
            for ( const [ dx, dy ] of [
                [ 0, y ],
                [ x, 0 ],
                [ -x, 0 ],
                [ 0, -y ],
                [ x, y * 0.5 ],
                [ -x, y * 0.5 ],
                [ x, -y * 0.5 ],
                [ -x, -y * 0.5 ],
            ] ) {
                const tag = { ...format, x: pin.x + dx, y: pin.y + dy, dx, dy };
                if ( !fits( tag, layout, taken ) ) continue;
                // Prefer a caption that is closer to its own building than
                // to any other. This matters most on nearly vertical rows.
                const distance = dx * dx + dy * dy;
                const close = pins.some(
                    ( p ) => p !== pin && ( p.x - tag.x ) ** 2 + ( p.y - tag.y ) ** 2 < distance * 1.03,
                );
                if ( close ) {
                    candidate ||= tag;
                    continue;
                }
                candidate = tag;
                break;
            }
            if ( candidate ) break;
        }
        if ( !candidate && pin.key === selected ) {
            // On a narrow comparison pane the closest neighbors can leave
            // room for a short code only on the selected foundation.
            for ( const dy of [ 8, 3, -4, 0 ] ) {
                const tag = {
                    ...compact,
                    w: 2 + pin.key.length * 7,
                    x: pin.x,
                    y: pin.y + dy,
                    dx: 0,
                    dy,
                };
                if (
                    fits(
                        tag,
                        layout,
                        taken.filter( ( item ) => item.plot !== pin ),
                    )
                ) {
                    candidate = tag;
                    break;
                }
            }
        }
        if ( candidate ) {
            tags[ pin.key ] = candidate;
            taken.push( { ...candidate, w: candidate.w + 2, h: candidate.h + 2 } );
        }
    }
    return tags;
}

// Reserve room for every short code and every visible mention first.
// An expanded name grows away from its own building. It must never
// remove a neighboring code or cover an arrow or another roof.
export function orbitNumbers( layout, pose, pins, tags, compass, arrows, selected ) {
    if ( Math.min( layout.width, layout.height ) < 360 ) return tags;
    const priority = ( p ) => ( p.key === selected ? 2 : p.cosine );
    const front = pins
        .filter(
            ( p ) =>
                p.included !== false &&
                p.cosine > 0.23 &&
                p.r >= 21 &&
                tags[ p.key ] &&
                !tags[ p.key ].compact,
        )
        .sort( ( a, b ) => priority( b ) - priority( a ) );
    if ( !front.length ) return tags;
    const roofs = new Map( pins.map( ( p ) => [ p, orbitRoof( p, layout, pose ) ] ) );
    const blocks = [ ...roofs.values() ].flat();
    if ( compass ) blocks.push( compass );
    for ( const { marker, points } of arrows ) {
        blocks.push( { ...marker, r: 15 } );
        for ( const p of points ) blocks.push( { x: p.x, y: p.y, r: 5 } );
    }
    const result = { ...tags };
    for ( const pin of front ) {
        const code = tags[ pin.key ];
        const caption = buildingCaption( pin.site );
        if ( !caption ) continue;
        const { number, h } = caption;
        const w = Math.max( code.w, caption.w );
        const axis = code.dx ? 'x' : 'y';
        const sign = Math.sign( code.dx || code.dy );
        const edge = Math.max( ...roofs.get( pin ).map( ( p ) => sign * ( p[ axis ] - pin[ axis ] ) + p.r ) );
        const side = code.dx
            ? sign * ( Math.max( edge + 1, Math.abs( code.dx ) - code.w / 2 ) + w / 2 )
            : 0;
        const dy = code.dx
            ? code.dy
            : sign * ( Math.max( edge + 1, Math.abs( code.dy ) - code.h / 2 ) + h / 2 );
        const others = Object.values( result ).filter( ( t ) => t !== code );
        // A small horizontal shift can keep both adjacent numbers readable.
        // Keep the middle half of the caption under its own foundation.
        const room = Math.min( w * 0.24, pin.r * 0.7 );
        for ( const dx of side ? [ side ] : [ 0, room / 2, -room / 2, room, -room ] ) {
            const label = { x: pin.x + dx, y: pin.y + dy, w, h, dx, dy, number };
            if ( !fits( label, layout, blocks ) ) continue;
            if ( !fits( { ...label, w: w + 6, h: h + 6 }, layout, others ) ) continue;
            const distance = dx * dx + dy * dy;
            if (
                pins.some(
                    ( p ) =>
                        p !== pin && ( p.x - label.x ) ** 2 + ( p.y - label.y ) ** 2 < distance * 1.15,
                )
            )
                continue;
            result[ pin.key ] = label;
            break;
        }
    }
    return result;
}
