import { lanes } from './atlas.js';
import { clamp } from './layout.js';
import { relationTypes } from '../paper-relations.js';
import { arc } from './curves.js';
import { mapLanes } from './mapLanes.js';

export function compactSystemName( system ) {
    return system.name
        .replace( /^Theoretical /, '' )
        .split( ' and ' )[ 0 ]
        .replace( /^./, ( s ) => s.toUpperCase() );
}

export function fits( { x, y, w, h }, { width, height }, occupied ) {
    return (
        x - w / 2 >= 4 &&
        y - h / 2 >= 4 &&
        x + w / 2 <= width - 4 &&
        y + h / 2 <= height - 4 &&
        occupied.every( ( box ) => {
            const dx = Math.abs( box.x - x ) - w / 2,
                dy = Math.abs( box.y - y ) - h / 2;
            if ( box.r ) return Math.max( 0, dx ) ** 2 + Math.max( 0, dy ) ** 2 >= box.r ** 2;
            return dx >= box.w / 2 || dy >= box.h / 2;
        } )
    );
}

function labelSpot( layout, body, occupied, { w, h } ) {
    const { width, height, level } = layout;
    const { x, y, r } = body;
    const gap =
        ( body.system ? body.extent * body.scale * 0.59 : r ) + h / 2 + ( height < 440 ? 5 : 12 );
    const center = clamp( x, w / 2 + 6, width - w / 2 - 6 );
    const side = Math.min( w / 3, 57 );
    const above =
        [ 'galaxy', 'link', 'linked', 'path', 'citations' ].includes( level ) && y < height * 0.49;
    const spots = [];
    if ( body.system && width < 660 && height > width * 1.3 && Math.abs( y / height - 0.5 ) > 0.2 ) {
        spots.push( [ center, above ? h / 2 + 14 : height - h / 2 - 14 ] );
    }
    for ( const direction of above ? [ -1, 1 ] : [ 1, -1 ] ) {
        for ( const offset of [ 0, side, -side ] ) {
            const tx = clamp( center + offset, w / 2 + 5, width - w / 2 - 5 );
            spots.push( [ tx, clamp( y + direction * gap, h / 2 + 5, height - h / 2 - 5 ) ] );
        }
    }
    for ( const direction of [ 1, -1 ] ) {
        const tx = x + direction * ( r + 18 + w / 2 );
        for ( const offset of [ 0, -h, h ] ) spots.push( [ tx, y + offset ] );
    }
    if ( level === 'link' ) {
        const tx = x < width / 2 ? w / 2 + 6 : width - w / 2 - 6;
        spots.push( [ tx, above ? h / 2 + 6 : height - h / 2 - 6 ] );
    }
    // Try more distant leaders only when a nearer caption would cover another planet.
    for ( let dy = r + h / 2 + 8; dy < gap + 112; dy += h * 0.65 ) {
        for ( const sign of [ 1, -1 ] ) {
            for ( const offset of [ 0, -w / 2, w / 2 ] ) {
                spots.push( [ center + offset, y + dy * sign ] );
            }
        }
    }
    const chosen = spots
        .map( ( [ x, y ] ) => ( { x, y, w, h } ) )
        .find( ( box ) => {
            // Keep captions outside the corridor for link names and arrowheads.
            if ( level === 'link' ) {
                if ( above ? box.y + h / 2 > y : box.y - h / 2 < y ) return false;
                if ( height < 205 && Math.abs( box.x - width / 2 ) < w / 2 + 48 ) return false;
            }
            return fits( box, layout, occupied );
        } );
    if ( chosen || ( level !== 'system' && !body.system ) ) return chosen;
    // Check labels can need a diagonal leader on a small system map.
    // Search outward from the planet, leaving the other targets clear.
    for ( let distance = r + h / 2 + 4; distance < 180; distance += 4 ) {
        for ( let i = 0; i < 32; i++ ) {
            const angle = ( Math.PI * i ) / 16;
            const box = {
                x: x + distance * Math.cos( angle ),
                y: y + distance * Math.sin( angle ),
                w,
                h,
            };
            if ( fits( box, layout, occupied ) ) return box;
        }
    }
}

function labelSize( name, font, compact, max, measure ) {
    const textWidth = measure( name, font );
    const w = Math.min( max, textWidth + 18 );
    const lines = Math.ceil( textWidth / Math.max( 1, w - 16 ) );
    const h = Math.min( 3, lines ) * ( font + 3 ) + ( compact ? 8 : 24 );
    return { w, h, name, font, compact };
}

function ringCaptions( layout, bodies, measure ) {
    const { width, height } = layout;
    const labels = [];
    // Keep the IDs on the same outer curve even when a small world
    // leaves part of its slot empty. Reserve this space for the arcs.
    const clearance = ( p ) => ( p.slotRadius ? p.slotRadius * p.scale : p.r );
    const reserved = bodies.map( ( p ) => ( { x: p.x, y: p.y, r: clearance( p ) + 2 } ) );
    const small = Math.min( width, height ) < 470;
    const dense = layout.dense;
    const tight = layout.stagger || layout.rimSpacing < 16;
    // On a crowded rim, never move an ID closer to a different paper.
    function available( spot, body ) {
        if ( !fits( spot, layout, reserved ) ) return false;
        if ( !layout.rimSpacing || layout.rimSpacing >= 13 ) return true;
        const distance = ( p ) => ( p.x - spot.x ) ** 2 + ( p.y - spot.y ) ** 2;
        const own = distance( body );
        return bodies.every( ( p ) => p === body || distance( p ) > own );
    }
    const offsets = tight
        ? [ 0, 0.055, -0.055, 0.11, -0.11, 0.205, -0.205, 0.315, -0.315, 0.46, -0.46 ]
        : [ 0, 0.26, -0.26, 0.51, -0.51, 0.9, -0.9 ];
    for ( const body of bodies ) {
        const { x, y, r, planet } = body;
        if ( x < 0 || x > width || y < 0 || y > height ) continue;
        const font = body.center
            ? clamp( r * 0.32, 12, 21 )
            : tight
              ? 10
              : dense
                ? 11
                : small
                  ? 12
                  : 14;
        const mono = !!layout.bridge || ( dense && !body.center );
        const name = body.letter || planet.id;
        const w = mono
            ? Math.ceil(
                  name.length * font * ( layout.stagger || layout.rimSpacing < 13 ? 0.6 : 0.63 ),
              )
            : Math.ceil( measure( name, font ) + ( small ? 5 : 12 ) );
        const h = dense ? ( layout.stagger || layout.rimSpacing ? font + 2 : 14 ) : small ? 19 : 24;
        const content = { name, body, compact: true, mono, w, h, font, line: '' };
        if ( body.center ) {
            labels.push( { ...content, x, y: y + 0.35 * r } );
            continue;
        }
        const ideal = {
            x: clamp( body.tag.x, w / 2 + 4, width - w / 2 - 4 ),
            y: clamp( body.tag.y, h / 2 + 4, height - h / 2 - 4 ),
            w,
            h,
        };
        if ( available( ideal, body ) ) {
            labels.push( { ...content, ...ideal } );
            reserved.push( ideal );
            continue;
        }
        const a = Math.atan2( body.tag.y - y, body.tag.x - x );
        // Try nearby positions on the same side of the rim.
        for ( const offset of offsets ) {
            const dx = Math.cos( a + offset );
            const dy = Math.sin( a + offset );
            const gap =
                clearance( body ) + ( small ? 7 : 15 ) + 0.5 * ( w * Math.abs( dx ) + h * Math.abs( dy ) );
            const spot = {
                x: clamp( x + gap * dx, w / 2 + 4, width - w / 2 - 4 ),
                y: clamp( y + gap * dy, h / 2 + 4, height - h / 2 - 4 ),
                w,
                h,
            };
            if ( !available( spot, body ) ) continue;
            labels.push( { ...content, ...spot } );
            reserved.push( spot );
            break;
        }
    }
    return { labels, reserved };
}

export function captions( layout, bodies, hover, measure ) {
    const { width, height, level } = layout;
    if ( level === 'neighbors' || level === 'topic' || level === 'bridge' )
        return ringCaptions( layout, bodies, measure );
    const small = width < 650 || height < 410;
    const planets = level !== 'galaxy';
    const reserved = bodies.map( ( b ) => ( {
        x: b.x,
        y: b.y,
        r: level === 'system' ? Math.max( b.r + 4, b.hit + 1 ) : b.r + 4,
    } ) );
    const labels = [];
    const targets = bodies.filter( ( b ) => !!b.planet === planets ).sort( ( a, b ) => b.r - a.r );
    // A hover must not move the button that triggered it.
    const extra = !planets && bodies.find( ( b ) => b.planet && b.key === hover );
    if ( !planets && !small ) targets.push( ...bodies.filter( ( b ) => b.fresh ) );
    if ( extra && !targets.includes( extra ) ) targets.push( extra );
    for ( const body of targets ) {
        const { x, y, r, system, planet } = body;
        if ( x < -1 || x > width + 1 || y < -1 || y > height + 1 ) continue;
        if ( system && level === 'system' ) continue;
        const compact = system
            ? height < 465 || ( width < 500 && height < 610 )
            : level === 'link'
              ? Math.min( y, height - y ) < r + 62
              : ( small && level !== 'galaxy' ) || ( body.fresh && level === 'galaxy' && !small );
        const order = body.step ? body.step + ' · ' : '';
        const shortName = system ? compactSystemName( system ) : order + planet.id;
        const font = ( system || level === 'link' ? 16 : 14 ) - ( small ? 2 : 0 );
        const max = Math.min( width - 12, small ? Math.max( 120, Math.min( 190, width * 0.455 ) ) : 282 );
        let content = labelSize( order + ( system || planet ).name, font, false, max, measure );
        let spot = !compact && labelSpot( layout, body, reserved, content );
        if ( !spot && level === 'link' && height > 195 ) {
            content = labelSize( planet.name, 12, true, max, measure );
            spot = labelSpot( layout, body, reserved, content );
        }
        if ( !spot ) {
            const size = level === 'system' && bodies.length > 16 && height < 230 ? 11 : 12;
            content = labelSize( shortName, size, true, max, measure );
            if ( level === 'system' || level === 'linked' ) {
                content.w = Math.ceil( measure( shortName, size ) + 5 );
                content.h = size + 5;
                if ( level === 'linked' ) {
                    content.w = Math.max( 24, content.w );
                    content.h = 24;
                }
            }
            spot = labelSpot( layout, body, reserved, content );
        }
        if ( !spot ) continue;
        const { w, h } = content;
        const dx = spot.x - x,
            dy = spot.y - y;
        const start = ( r + 5 ) / Math.hypot( dx, dy );
        const end = 1 - 0.5 / Math.max( Math.abs( dx / w ), Math.abs( dy / h ) );
        const line =
            end - start > 0.06
                ? `M${x + dx * start},${y + dy * start} L${x + dx * end},${y + dy * end}`
                : '';
        labels.push( { ...spot, ...content, body, line } );
        reserved.push( spot );
    }
    return { labels, reserved };
}

export function neighborRoutes( layout, bodies, rows, activeId, focusId ) {
    const center = bodies[ 0 ];
    const byId = new Map( bodies.map( ( body ) => [ body.planet.id, body ] ) );
    const small = Math.min( layout.width, layout.height ) < 460;
    const citations = layout.level === 'citations';
    return rows.flatMap( ( { planet, links }, side ) => {
        const peer = byId.get( planet.id );
        if ( !peer ) return [];
        const length = Math.hypot( center.x - peer.x, center.y - peer.y );
        if ( length < center.r + peer.r + 6 ) return [];
        const gap = Math.min( length * 0.14, small ? 14 : 32 );
        return links.map( ( link, i ) => {
            const from = byId.get( link.from );
            const to = byId.get( link.to );
            const sign = center === from ? 1 : -1;
            const direction = citations && side === 1 ? -sign : sign;
            const bend = direction * ( 0.115 * length + gap * ( i - ( links.length - 1 ) / 2 ) );
            const directed = relationTypes[ link.type ].directed;
            return {
                key: link.id,
                link,
                ...lanes[ link.type ],
                peer: planet.id,
                path: arc( from, to, bend, directed, true ).path,
                directed,
                chosen: focusId ? link.id === focusId : activeId === planet.id,
                width:
                    ( citations ? 1.5 : small ? 0.72 : 0.95 ) +
                    link.importanceScore * ( small ? 0.31 : 0.53 ),
            };
        } );
    } );
}

export function starRoutes( layout, bodies, bundles, reserved, active ) {
    const stars = new Map( bodies.filter( ( b ) => b.system ).map( ( b ) => [ b.system.name, b ] ) );
    const used = [ ...reserved ];
    const routes = [];
    for ( const bundle of [ ...bundles ].sort( ( a, b ) => b.links.length - a.links.length ) ) {
        // A mixed route has no arrow. Even one undirected record makes a
        // single direction misleading.
        const reverse = bundle.flow.reverse === bundle.links.length;
        const directed = reverse || bundle.flow.forward === bundle.links.length;
        const from = stars.get( reverse ? bundle.second.name : bundle.first.name );
        const to = stars.get( reverse ? bundle.first.name : bundle.second.name );
        if ( !from || !to ) continue;
        const length = Math.hypot( from.x - to.x, from.y - to.y );
        if ( length < from.r + to.r + 2 ) continue;
        let best,
            score = -Infinity;
        for ( const factor of [ 0.17, -0.17, 0.31, -0.31, 0.06, -0.06 ] ) {
            const candidate = arc( from, to, length * factor, directed );
            let rating = -Math.abs( Math.abs( factor ) - 0.17 );
            for ( let k = 1; k < 16; k++ ) {
                const { x, y } = candidate.sample( k / 16 );
                if ( !fits( { x, y, w: 6, h: 6 }, layout, used ) ) rating -= 0.2;
                for ( const star of stars.values() ) {
                    if (
                        star !== from &&
                        star !== to &&
                        Math.hypot( x - star.x, y - star.y ) < star.r * 3
                    )
                        rating -= 2;
                }
            }
            if ( rating > score ) {
                best = candidate;
                score = rating;
            }
        }
        const chosen = active === bundle.key;
        let badge;
        if ( chosen || ( layout.width > 580 && layout.height > 420 ) ) {
            badge = [ 0.5, 0.42, 0.58, 0.34, 0.66 ]
                .map( ( t ) => ( { ...best.sample( t ), w: 31, h: 31 } ) )
                .find( ( box ) => fits( box, layout, used ) );
            if ( badge ) used.push( badge );
        }
        const type = bundle.links[ 0 ].type;
        const singleType = bundle.links.every( ( link ) => link.type === type );
        routes.push( {
            key: bundle.key,
            bundle,
            badge,
            center: best.sample( 0.5 ),
            path: best.path,
            chosen,
            directed,
            reverse,
            arrow: singleType ? type : 'mixed',
            color: singleType ? lanes[ type ].color : '#b8e0ec',
            width: 0.7 + Math.sqrt( bundle.links.length ) * 0.36,
        } );
    }
    return routes;
}

const briefTypes = { comparison: 'Methods', problem: 'Problem' };
function routeBadge( layout, route, type, used, measure ) {
    const compact = layout.width < 650 || layout.height < 400;
    const font = compact ? 11 : 12;
    const labels = [ relationTypes[ type ].label, briefTypes[ type ] ];
    if ( layout.width < 320 ) labels.reverse();
    for ( const text of labels ) {
        if ( !text ) continue;
        const w = measure( text, font ) + ( compact ? 18 : 28 );
        const h = compact ? 28 : 34;
        // Start in the middle and move out in small steps. On a phone the
        // usable span between two planets can be just a few pixels wide.
        for ( let i = 0; i <= 24; i++ ) {
            const t = 0.5 + Math.ceil( i / 2 ) * ( i % 2 ? -0.03 : 0.03 );
            const spot = { ...route.sample( t ), text, w, h };
            if ( !fits( spot, layout, used ) ) continue;
            used.push( spot );
            return spot;
        }
    }
}

// A badge opens exactly one record. A label that hides a neighboring
// line or its direction would make the two records hard to distinguish.
export function pairBadges( layout, bodies, labels, routes, measure ) {
    const used = [
        ...labels,
        ...bodies.map( ( p ) => ( { x: p.x, y: p.y, r: p.hit + 7 } ) ),
        ...routes.filter( ( row ) => row.arrow ).map( ( row ) => ( { ...row.center, r: 14 } ) ),
    ];
    const buttons = [];
    for ( const route of routes ) {
        const nearby = routes
            .filter( ( row ) => row !== route )
            .flatMap( ( row ) => row.line.map( ( p ) => ( { ...p, r: 9 } ) ) );
        const badge = routeBadge( layout, route, route.link.type, [ ...used, ...nearby ], measure );
        if ( !badge ) continue;
        used.push( badge );
        buttons.push( { ...route, key: route.link.id, badge } );
    }
    return buttons;
}

// Each curve joins exactly two results that one record lists. A record
// that names several results can contribute several curves. Clip the ends
// at the building controls and omit curves to sites behind the horizon.
export function resultRoutes( layout, pins, { origin, target }, active, reserved, measure ) {
    const at = new Map( pins.map( ( pin ) => [ pin.key, { ...pin, r: Math.max( 11, pin.r * 1.15 ) } ] ) );
    const start = at.get( origin.key );
    if ( !start ) return [];
    const routes = [];
    for ( const group of origin.groups ) {
        const plots = group.targets.map( ( row ) => at.get( row.key ) ).filter( Boolean );
        for ( const row of group.targets ) {
            const end = at.get( row.key );
            if ( !end ) continue;
            const dx = end.x - start.x,
                dy = end.y - start.y;
            const length = Math.hypot( dx, dy );
            if ( length < start.r + end.r + 6 ) continue;
            // Fan out from the origin. Separate parallel records without
            // drawing through the next building's line.
            const distances = plots.map(
                ( pin ) => ( ( pin.x - end.x ) * dy - ( pin.y - end.y ) * dx ) / length,
            );
            const spread = distances.reduce( ( sum, v ) => sum + v, 0 ) / plots.length;
            const gap = Math.min( length * 0.24, 102, ...distances.filter( Boolean ).map( Math.abs ) );
            const bend =
                plots.length === 1 ? ( row.links.length > 1 ? 0 : length * 0.135 ) : spread * 0.66;
            row.links.forEach( ( link, i ) => {
                const key = link.id + '/' + row.key;
                const offset = ( i - ( row.links.length - 1 ) / 2 ) * gap;
                routes.push( {
                    key,
                    link,
                    ...lanes[ link.type ],
                    ...arc( start, end, bend + offset ),
                    results: [ origin, row ],
                    chosen: active ? active === 'r-' + key || active === row.key : row === target,
                    width: row === target ? 2.5 : 1.7,
                } );
            } );
        }
    }
    if ( layout.width >= 540 && layout.height >= 390 ) {
        const used = [ ...reserved ];
        for ( const line of routes ) {
            if ( line.results[ 1 ] !== target ) continue;
            const obstacles = routes
                .filter( ( item ) => item !== line )
                .flatMap( ( item ) =>
                    Array.from( { length: 31 }, ( _, i ) => ( { ...item.sample( i / 30 ), r: 6 } ) ),
                );
            line.badge = routeBadge( layout, line, line.link.type, [ ...used, ...obstacles ], measure );
            if ( line.badge ) used.push( line.badge );
        }
    }
    return routes;
}

export function paperRoutes(
    layout,
    bodies,
    pairs,
    activeId,
    focusId,
    reserved = [],
    measure = ( s, font ) => s.length * font * 0.57,
) {
    if ( layout.level === 'topic' || layout.level === 'bridge' )
        return mapLanes( layout, bodies, pairs, activeId, focusId );
    const byId = new Map( bodies.filter( ( b ) => b.planet ).map( ( b ) => [ b.planet.id, b ] ) );
    const routes = [];
    const used = [ ...reserved ];
    for ( const links of pairs.values() ) {
        const { from, to } = links[ 0 ];
        if ( !byId.has( from ) || !byId.has( to ) ) continue;
        if ( layout.level === 'system' && activeId !== from && activeId !== to ) continue;
        const a = byId.get( from ),
            b = byId.get( to );
        const length = Math.hypot( a.x - b.x, a.y - b.y );
        if ( length < a.r + b.r + 12 ) continue;
        const detailed = layout.level === 'link';
        const gap = detailed
            ? layout.height > layout.width
                ? Math.min( layout.width * 0.45, length * 0.47 )
                : Math.min( 96, length * ( layout.width < 320 ? 0.36 : 0.28 ) )
            : Math.min( 36, length * 0.2 );
        links.forEach( ( link, i ) => {
            const sign = link.from === from ? 1 : -1;
            const directed = relationTypes[ link.type ].directed;
            const offset = gap * ( i - ( links.length - 1 ) / 2 );
            const bend = sign * ( offset + ( detailed && links.length > 1 ? 0 : 0.14 * length ) );
            const line = arc( byId.get( link.from ), byId.get( link.to ), bend, directed );
            routes.push( {
                key: link.id,
                link,
                ...lanes[ link.type ],
                directed,
                path: line.path,
                chosen: link.id === focusId,
                width: 0.95 + link.importanceScore * 0.53,
                badge: detailed ? routeBadge( layout, line, link.type, used, measure ) : null,
            } );
        } );
    }
    return routes;
}
