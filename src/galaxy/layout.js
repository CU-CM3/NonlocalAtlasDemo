import { seedFor } from './worlds.js';
import { bridgeLayout } from './bridge.js';
import { pathWorlds } from './pathWorlds.js';
import { districtLayout, districtTarget } from './districts.js';
import { geography } from './geography.js';
import { orbitalTarget } from './orbitalTarget.js';
import { globeSize, planetScale, relativeSizes } from './planetSizes.js';
export { planetScale };

// World units match CSS pixels on the plane through the camera target.
// Bodies at different depths keep the same perspective in WebGL and in the labels.
export const clamp = ( n, min, max ) => Math.max( min, Math.min( n, max ) );
export const cameraDistance = ( w, h ) => Math.max( w, h ) * 1.5;

export function rotate( [ x, y, z ], { yaw, pitch } ) {
    const side = x * Math.cos( yaw ) + z * Math.sin( yaw );
    const far = z * Math.cos( yaw ) - x * Math.sin( yaw );
    return [
        side,
        y * Math.cos( pitch ) - far * Math.sin( pitch ),
        far * Math.cos( pitch ) + y * Math.sin( pitch ),
    ];
}

export function project( position, { width, height }, camera ) {
    const d = cameraDistance( width, height );
    const [ x, y, z ] = rotate( position, camera );
    const scale = ( camera.zoom * d ) / ( d - z );
    return {
        x: ( 0.5 + camera.x ) * width + x * scale,
        y: ( 0.5 + camera.y ) * height - y * scale,
        z,
        scale,
    };
}

export const homeCamera = { x: 0, y: 0, yaw: 0, pitch: 0, zoom: 1 };

export function orbitPoint( orbit, phase ) {
    const { center, radius, tilt, roll } = orbit;
    const x = radius * Math.cos( phase );
    const y = radius * Math.sin( phase );
    return [
        center[ 0 ] + x * Math.cos( roll ) - y * tilt * Math.sin( roll ),
        center[ 1 ] + x * Math.sin( roll ) + y * tilt * Math.cos( roll ),
        center[ 2 ] + y * Math.sqrt( 1 - tilt * tilt ),
    ];
}

function starPositions( n, portrait ) {
    // Keep the busiest area near the middle. Stagger the others for depth and clear sight lines.
    if ( n === 5 )
        return portrait
            ? [
                  [ 0.5, 0.482, 0.04 ],
                  [ 0.737, 0.212, -0.12 ],
                  [ 0.75, 0.773, -0.045 ],
                  [ 0.238, 0.206, 0.04 ],
                  [ 0.241, 0.752, 0.08 ],
              ]
            : [
                  [ 0.478, 0.47, 0.06 ],
                  [ 0.786, 0.269, -0.06 ],
                  [ 0.737, 0.737, 0.065 ],
                  [ 0.192, 0.239, -0.105 ],
                  [ 0.198, 0.69, 0.012 ],
              ];
    if ( n === 1 ) return [ [ 0.5, 0.5, 0 ] ];
    if ( n === 2 )
        return portrait
            ? [
                  [ 0.46, 0.27, -0.05 ],
                  [ 0.54, 0.72, 0.04 ],
              ]
            : [
                  [ 0.27, 0.42, -0.04 ],
                  [ 0.73, 0.57, 0.04 ],
              ];
    if ( n === 4 )
        return [
            [ 0.26, 0.29, 0.02 ],
            [ 0.73, 0.244, -0.05 ],
            [ 0.743, 0.711, 0.04 ],
            [ 0.273, 0.752, -0.06 ],
        ];
    const columns = Math.ceil( Math.sqrt( n * ( portrait ? 0.7 : 1.24 ) ) );
    const rows = Math.ceil( n / columns );
    return Array.from( { length: n }, ( _, i ) => {
        const row = Math.floor( i / columns );
        const count = Math.min( columns, n - row * columns );
        return [ ( ( i % columns ) + 0.5 ) / count, ( row + 0.5 ) / rows, 0.09 * Math.sin( i * 4 ) ];
    } );
}

function bodyFor( planet, position, radius ) {
    const seed = seedFor( planet.id );
    return {
        key: 'p-' + planet.id,
        planet,
        position,
        radius,
        seed,
        color: planet.color,
        ring: planet.paper.tier === 'core',
    };
}

function orbitLayout( layout, system, anchor, extent, order, close ) {
    const { width, height, bodies, orbits } = layout;
    const count = system.planets.length;
    const crowded = count > 12;
    const separate = close || Math.min( width, height ) >= 480;
    const d = cameraDistance( width, height );
    const [ u, v, depth ] = anchor;
    const center = [ ( u - 0.5 ) * width * ( 1 - depth ), ( 0.5 - v ) * height * ( 1 - depth ), d * depth ];
    const tilt = close
        ? clamp( ( Math.min( width, height ) / extent ) * 0.39, 0.42, 0.76 )
        : crowded
          ? separate
              ? 0.83
              : 0.57
          : 0.49 + 0.05 * ( order % 3 ) + ( separate ? clamp( 0.53 - extent / 300, 0, 0.23 ) : 0 );
    const roll = close
        ? ( width < 0.85 * height ? Math.PI / 2 : 0 ) + 0.13
        : [ 0.21, -0.29, 0.24, -0.14, 0.25 ][ order % 5 ];
    if ( close ) {
        // Bound the near edge of the tilted orbit after the perspective divide.
        // The final term leaves room for a planet and its atmosphere.
        const fit = ( span, angle ) => {
            const half = span * 0.472;
            const depth = ( Math.sqrt( 1 - tilt * tilt ) * half ) / d;
            return (
                half /
                ( Math.hypot( Math.cos( angle ), Math.abs( Math.sin( angle ) ) * tilt + depth ) + 0.098 )
            );
        };
        extent = Math.min( extent, fit( width, roll ), fit( height, Math.PI / 2 - roll ) );
    }
    const scale = extent * ( 1 - depth );
    const starRadius = close ? scale * 0.105 : clamp( scale * 0.099, Math.min( 5, scale * 0.21 ), 23 );
    bodies.push( {
        key: 's-' + system.name,
        system,
        position: center,
        radius: starRadius,
        extent,
        color: system.color,
        seed: seedFor( system.name ),
    } );
    // Publication year orders the orbits. Angle only separates markers.
    const occupied = [
        {
            x: u * width,
            y: v * height,
            r: starRadius / ( 1 - depth ),
            target: Math.max( close ? 12.5 : 21, starRadius / ( 1 - depth ) + 3 ),
        },
    ];
    // A tighter tilt on short screens needs more samples on each orbit.
    // Keep the inner edge clear of the star and its pointer target.
    const inner = crowded
        ? close
            ? 0.29
            : 0.34
        : close
          ? clamp( 40 / extent, 0.34, count > 8 ? 0.53 : 0.42 )
          : clamp( ( separate ? 46 : 9.5 ) / extent, 0.34, 0.5 );
    const steps = crowded ? 96 : separate && extent < 150 ? 120 : 36;
    for ( const [ i, planet ] of system.planets.entries() ) {
        // Equal areas leave more room between the crowded inner orbits.
        const progress = i / Math.max( 1, count - 1 );
        const fraction = crowded
            ? Math.sqrt( inner ** 2 + ( 1 - inner ** 2 ) * progress )
            : count === 1
              ? 0.74
              : inner + ( 1 - inner ) * progress;
        const orbit = {
            center,
            radius: fraction * scale,
            tilt,
            roll,
            color: system.color,
            id: planet.id,
        };
        orbits.push( orbit );
        // Compensate for depth in the initial view. The same count has
        // the same apparent radius on each orbit, even across systems.
        const r =
            planetScale( planet ) *
            ( close
                ? clamp( scale * 0.058, Math.min( 8.5, scale * ( crowded ? 0.06 : 0.08 ) ), 42 )
                : clamp(
                      Math.min(
                          Math.max( width, height ) * 0.0078,
                          Math.min( width, height ) * ( crowded && !separate ? 0.011 : 0.014 ),
                      ),
                      2,
                      15,
                  ) );
        const start = order * 1.47 + i * 2.4 + 0.47;
        let best = -Infinity,
            position,
            chosen;
        for ( let j = 0; j < steps; j++ ) {
            const candidate = orbitPoint( orbit, start + ( j * 2 * Math.PI ) / steps );
            const point = project( candidate, layout, homeCamera );
            const target = Math.max( 12.5, r + 3 );
            // Perspective can bring distant markers together near the edge of a screen.
            // Compare projected bodies and leave space for their pointer targets.
            let gap = Infinity,
                clear = Infinity;
            for ( const p of occupied ) {
                const dx = Math.abs( point.x - p.x ),
                    dy = Math.abs( point.y - p.y );
                const distance = Math.hypot( dx, dy );
                gap = Math.min( gap, distance - r - p.r );
                const space = separate && !close ? Math.max( dx, dy ) : distance;
                clear = Math.min( clear, space - target - p.target );
            }
            // Resolve an overlap before comparing the remaining space.
            const score =
                ( gap +
                    ( separate ? 16 : 0.8 ) * Math.min( 0, clear ) +
                    90 * Math.min( 0, ( separate ? clear : gap ) - 0.5 ) ) /
                    extent +
                ( crowded ? 0.035 : 0.062 ) * Math.cos( ( j * 2 * Math.PI ) / steps );
            if ( score > best ) {
                position = candidate;
                chosen = { x: point.x, y: point.y, r, target, scale: point.scale };
                best = score;
            }
        }
        occupied.push( chosen );
        bodies.push( bodyFor( planet, position, r / chosen.scale ) );
    }
}

export const buildingHitHeight = 0.58;

// Use the same coordinates at every altitude. A selected paper gets a
// closer view, but its diameter still tells readers about its result count.
export function surfaceSites( planet ) {
    const { normals } = geography( planet );
    const size = 0.047 / globeSize( planet );
    return planet.sites.map( ( site, i ) => ( { site, normal: normals[ i ], size } ) );
}

function surfaceLayout( layout, planet ) {
    const { width, height } = layout;
    const edge = Math.min( width, height ) * globeSize( planet );
    const radius = edge / Math.hypot( 1, edge / cameraDistance( width, height ) );
    layout.bodies.push( bodyFor( planet, [ 0, 0, 0 ], radius ) );
    layout.sites = surfaceSites( planet ).map( ( plot ) => ( {
        ...plot,
        key: plot.site.code,
        planet,
        position: plot.normal.map( ( a ) => a * radius ),
        size: plot.size * radius,
    } ) );
}

// Show the selected result once. Group the other buildings by their actual
// paper, even when several link records name the same result. Put the plots
// across each line of sight so one building cannot hide the next one.
function resultLayout( layout, { origin } ) {
    const { width, height } = layout;
    const span = Math.min( width, height );
    const d = cameraDistance( width, height );
    const count = origin.groups.length;
    const ratio = relativeSizes( [ origin.planet, ...origin.groups.map( ( group ) => group.planet ) ] );
    const horizontal = count === 1 && width > height;
    // In a very shallow window the labels fit beside each planet.
    // Reserve enough of the remaining height for two independent taps.
    const strip = count === 2 && height < 169 && width >= 2 * height;
    const along = count === 1 ? 0.252 : strip ? 0.11 : width > height ? 0.182 : 0.237;
    const clearance = height * ( 0.5 - along ) - 26;
    const radius =
        count === 1
            ? Math.min( Math.max( width, height ) * 0.174, span * 0.265 )
            : strip
              ? Math.min( 36, span * 0.295 )
              : Math.min(
                    ( width * 0.385 ) / count,
                    height * ( width > 1.54 * height ? 0.193 : 0.16 ),
                    Math.max( span * 0.13, clearance ),
                );
    function place( planet, results, x, y, z ) {
        const scale = 1 - z / d;
        const center = [ x * width * scale, y * height * scale, z ];
        const body = bodyFor( planet, center, radius * ratio( planet ) * scale );
        layout.bodies.push( body );
        const n = results.length;
        const step = Math.min( 0.91, 1.18 / Math.max( n - 1, 1 ) );
        const size = body.radius * Math.min( n === 1 ? 0.264 : 0.208, step * 0.31 );
        results.forEach( ( result, index ) => {
            // Compensate for the off-axis perspective at the outer planets.
            const offset = step * ( index - ( n - 1 ) / 2 );
            const nx = ( -0.83 * x * width ) / d + ( horizontal ? 0 : offset );
            const ny = ( -0.83 * y * height ) / d + ( horizontal ? -offset : 0.13 );
            const normal = [ nx, ny, Math.sqrt( 1 - nx * nx - ny * ny ) ];
            layout.sites.push( {
                site: result.site,
                planet,
                key: result.key,
                center,
                normal,
                position: normal.map( ( v ) => v * body.radius ),
                size,
                tagSide: horizontal ? Math.sign( x ) : 0,
            } );
        } );
    }
    const depth = span * 0.064;
    place( origin.planet, [ origin ], horizontal ? -along : 0, horizontal ? -0.054 : -along, depth );
    origin.groups.forEach( ( { planet, targets }, i ) => {
        const offset = ( i + 0.5 ) / count - 0.5;
        place( planet, targets, horizontal ? along : offset, horizontal ? 0.054 : along, -depth );
    } );
}

// Keep the two comparison planets level. The third planet sits closer to the
// camera. The same two lines can point in or out without moving the planets.
function citationLayout( layout, atlas, { from, to, citations } ) {
    const { width, height, bodies } = layout;
    const portrait = height > 1.14 * width;
    const span = Math.min( width, height );
    const distance = cameraDistance( width, height );
    const radius = Math.min( span * 0.113, Math.max( width, height ) * 0.102 );
    const first = atlas.planets.get( from );
    const second = atlas.planets.get( to );
    const third = citations.current?.planet;
    // A different shared citation should not resize the two papers.
    const ratio = relativeSizes( [
        first,
        second,
        ...Object.values( citations.groups )
            .flat()
            .map( ( row ) => row.planet ),
    ] );
    function add( planet, along, across, z ) {
        const scale = 1 - z / distance;
        const x = width * ( portrait ? across : along ) * scale;
        const y = -height * ( portrait ? along : across ) * scale;
        bodies.push( bodyFor( planet, [ x, y, z ], radius * ratio( planet ) * scale ) );
    }
    if ( third ) add( third, 0, 0.193, span * 0.135 );
    const cross = third ? -0.178 : 0;
    add( first, -0.274, cross, -span * 0.064 );
    add( second, 0.274, cross, -span * 0.064 );
}

function pathLayout( layout, atlas, { ids, count } ) {
    const { width, height } = layout;
    const portrait = height > 1.1 * width;
    const length = ids.length;
    const planets = ids.map( ( id ) => atlas.planets.get( id ) );
    const ratio = relativeSizes( planets );
    const d = cameraDistance( width, height );
    const radius = Math.min(
        ( Math.max( width, height ) * 0.31 ) / length,
        Math.min( width, height ) * 0.127,
    );
    // Alternate the stops across the long axis. The offset makes each leg legible
    // in narrow panes and keeps the order clear when there is no arrow.
    planets.forEach( ( planet, index ) => {
        const along = ( index + 0.63 ) / ( length + 0.26 ) - 0.5;
        const across = ( index % 2 ? 0.146 : -0.146 ) + 0.028 * Math.sin( index * 1.7 );
        const position = [
            width * ( portrait ? across : along ),
            -height * ( portrait ? along : across ),
            radius * Math.cos( index * 2 ) * 0.67,
        ];
        layout.bodies.push( {
            ...bodyFor( planet, position, radius * ratio( planet ) * ( 1 - position[ 2 ] / d ) ),
            step: count === 0 ? undefined : index + 1,
        } );
    } );
}

// Use distance along the projected ellipse, not equal angles. This leaves
// similar space for each planet at the long and short ends of a phone screen.
function ellipse( rx, ry, margin, { dense, rimSpacing, splitRim, level } ) {
    // In a crowded view a superellipse gives the planets near the ends
    // enough room for their rings. Use the ordinary ellipse when it fits.
    const elongated = dense && Math.max( rx, ry ) > 2 * Math.min( rx, ry );
    const power = rimSpacing < 13 ? 6 : rimSpacing < 18 || elongated ? 4 : 2;
    // Displace the label along the normal so it stays closest to its planet,
    // even near the corners of a wide projection.
    function point( a, offset ) {
        const x = Math.sin( a ),
            y = Math.cos( a );
        if ( power > 2 ) {
            const u = x ** ( power - 2 );
            const v = y ** ( power - 2 );
            const radius = ( x * x * u + y * y * v ) ** ( -1 / power );
            const norm = Math.hypot( x * u * ry, y * v * rx );
            return [
                x * ( rx * radius + ( offset * u * ry ) / norm ),
                y * ( ry * radius + ( offset * v * rx ) / norm ),
            ];
        }
        const length = Math.hypot( x * ry, y * rx );
        return [ x * ( rx + ( offset * ry ) / length ), y * ( ry + ( offset * rx ) / length ) ];
    }
    const step = Math.PI / 100;
    const distances = [ 0 ];
    // With status rings, space planets by their centers. On a dense rim,
    // measure halfway to the IDs to leave room for the text as well.
    const inset =
        level === 'topic' || splitRim ? 0 : rimSpacing ? ( dense ? margin * 0.55 : 0 ) : margin;
    const line = rimSpacing < 10 ? 16 : rimSpacing ? 20 : 14;
    let previous = point( 0, inset );
    for ( let i = 1; i <= 200; i++ ) {
        const next = point( step * i, inset );
        const dx = Math.abs( next[ 0 ] - previous[ 0 ] );
        const dy = Math.abs( next[ 1 ] - previous[ 1 ] );
        // The smallest caption is about 21 by 14 px. On a dense rim the
        // rectangles need clearance on either axis, not both axes.
        const length = dense ? Math.max( dx / 21, dy / line ) : Math.hypot( dx, dy );
        distances.push( distances[ i - 1 ] + length );
        previous = next;
    }
    return ( fraction, offset ) => {
        const length = distances.at( -1 ) * ( fraction - Math.floor( fraction ) );
        const end = distances.findIndex( ( x ) => x > length );
        const t = ( length - distances[ end - 1 ] ) / ( distances[ end ] - distances[ end - 1 ] );
        const a = step * ( end - 1 + t );
        return [ ...point( a, offset ), Math.cos( a - 0.51 ) ];
    };
}

function ringLayout( layout, { planet, neighbors, collection, topic } ) {
    const { width, height, bodies } = layout;
    const span = Math.min( width, height );
    const { rows, groups } = topic || neighbors;
    if ( topic ) layout.topicLinks = topic.links;
    const n = rows.length;
    const single = n === 1;
    const worlds = rows.map( ( row ) => row.planet );
    const ratio = relativeSizes( topic ? worlds : [ planet, ...worlds ] );
    // A topic treats every paper equally. A link view has a paper at its center.
    if ( !topic ) {
        const center = single ? [ -width * 0.17, -height * 0.05, 0 ] : [ 0, 0, 0 ];
        const radius = span * ( n === 0 ? 0.269 : n <= 5 ? 0.157 : 0.135 );
        bodies.push( { ...bodyFor( planet, center, radius ), center: true } );
    }
    if ( !n ) return;
    const d = cameraDistance( width, height );
    const space = ( width + height ) / n;
    layout.dense =
        space < ( span >= 470 ? 34 : 28 ) || ( Math.max( width, height ) > span * 2 && space < 46 );
    if ( collection || layout.dense ) layout.rimSpacing = space;
    const gap = n < 3 ? 0 : clamp( ( span - 160 ) * 0.001, 0.095, 0.5 );
    const units = n + gap * groups.length;
    const spacing = ( 1.21 * ( width + height ) ) / units;
    const fraction = topic
        ? ( 0.05 + 0.14 / n ) * clamp( span / ( n * 22 ), 0.88, 1 )
        : 0.044 + 0.133 / Math.max( 3, n );
    // On the smallest maps reserve more room along the curve for
    // three-character IDs. Scale all slots back to the same total.
    const packed = space < 13;
    const longId = space < 10 ? 1.4 : 1.27;
    const weight = ( row ) => ( packed && row.planet.id.length > 2 ? longId : 1 );
    const unit = n / rows.reduce( ( sum, row ) => sum + weight( row ), 0 );
    const size = Math.min(
        spacing * ( packed ? 0.172 : layout.dense ? 0.215 : 0.233 ),
        span * fraction,
    );
    // Alternate large collections across the rim to keep adjacent IDs separate.
    layout.splitRim = space < 9;
    const clearance = !layout.splitRim && space < 16 ? 10 : 13;
    const margin = size + ( layout.dense ? clearance : span < 470 ? 18 : 29 );
    const rx = Math.max(
        width * 0.26,
        width * 0.5 - margin - ( layout.dense ? 15 : span < 470 ? 18 : 28 ),
    );
    const ry = Math.max(
        height * 0.26,
        height * 0.5 - margin - ( layout.dense ? 11 : span < 470 ? 14 : 20 ),
    );
    const ring = ellipse(
        topic ? Math.min( rx, 2.75 * ry ) : rx,
        topic ? Math.min( ry, 2.75 * rx ) : ry,
        margin,
        layout,
    );
    // The tilt gives the ring depth. Remove perspective distortion at the home
    // position so the color arcs follow their own planets throughout a rotation.
    function at( slot, extra = 0 ) {
        const turn = n < 3 ? 0.18 + Math.floor( slot ) * 0.5 : slot / units + ( n === 3 ? 0.075 : 0 );
        const [ x, y, depth ] = ring( turn, extra );
        const z = ( span * 0.19 * depth ) / d;
        return [ x * ( 1 - z ), y * ( 1 - z ), d * z ];
    }
    layout.sectors = [];
    let start = 0;
    for ( const { system, rows } of groups ) {
        const count = unit * rows.reduce( ( sum, row ) => sum + weight( row ), 0 );
        const first = start + gap / 2;
        if ( n >= 3 ) {
            const steps = Math.ceil( ( 160 * count ) / units );
            const points = Array.from( { length: steps + 1 }, ( _, i ) =>
                at( first + ( i * count ) / steps, size + ( span < 430 ? 4 : 8 ) ),
            );
            layout.sectors.push( { system, points } );
        }
        let cursor = first;
        for ( const row of rows ) {
            const slot = unit * weight( row );
            const middle = cursor + slot / 2;
            cursor += slot;
            const side = layout.splitRim && bodies.length % 2 ? -1 : 1;
            const position = at( middle, layout.splitRim ? side * 4 : 0 );
            const slotRadius = size * ( 1 - position[ 2 ] / d );
            const radius = slotRadius * ratio( row.planet );
            const tag = at( middle, side * margin );
            bodies.push( { ...bodyFor( row.planet, position, radius ), tag, slotRadius } );
            // Keep room for an arrow even in a short landscape viewport.
            const distance = Math.hypot( position[ 0 ], position[ 1 ] ) / ( 1 - position[ 2 ] / d );
            if ( !single && !topic )
                bodies[ 0 ].radius = Math.max(
                    span * 0.088,
                    Math.min( bodies[ 0 ].radius, distance - size - 20 ),
                );
        }
        start += gap + count;
    }
    // The center has its own magnification. Limit its available room
    // before applying the scale so that a narrow panel retains the ratio.
    if ( !topic ) bodies[ 0 ].radius *= ratio( planet );
}

export function sceneLayout( atlas, view, width, height ) {
    const layout = { width, height, level: view.level, bodies: [], sites: [], orbits: [] };
    const portrait = width < 0.85 * height;
    if ( view.landed && view.planet.sites.length )
        return districtLayout( layout, view.planet, cameraDistance( width, height ) );
    if ( view.level === 'surface' ) {
        surfaceLayout( layout, view.planet );
        const pair = view.mention || view.measure;
        if ( pair ) {
            if ( view.mention ) layout.mention = true;
            else layout.measure = true;
            // Keep both buildings on their original plots. The other plots
            // are outside this reading view, regardless of their check status.
            layout.sites = [ pair.from, pair.to ].map( ( site ) =>
                layout.sites.find( ( plot ) => plot.site === site ),
            );
        }
    } else if ( view.level === 'result-path' ) {
        pathWorlds(
            layout,
            view.resultPath,
            cameraDistance( width, height ),
            buildingHitHeight,
            bodyFor,
        );
    } else if ( view.level === 'bridge' ) {
        bridgeLayout( layout, view.bridge, cameraDistance( width, height ), bodyFor );
    } else if ( view.level === 'neighbors' || view.level === 'topic' ) {
        ringLayout( layout, view );
        const origin = view.collection?.origin;
        if ( origin ) {
            const body = layout.bodies[ 0 ];
            const normal = [ 0, 0.21, Math.sqrt( 1 - 0.21 ** 2 ) ];
            layout.sites.push( {
                ...origin,
                center: body.position,
                normal,
                position: normal.map( ( n ) => n * body.radius ),
                size: body.radius * 0.24,
            } );
        }
    } else if ( view.level === 'citations' ) {
        citationLayout( layout, atlas, view );
    } else if ( view.level === 'linked' ) {
        resultLayout( layout, view.linked );
    } else if ( view.level === 'path' ) {
        pathLayout( layout, atlas, view.trace );
    } else if ( view.level === 'link' ) {
        const { from, to } = view.link;
        const d = cameraDistance( width, height );
        const ratio = relativeSizes( [ atlas.planets.get( from ), atlas.planets.get( to ) ] );
        const offset = width * ( portrait ? 0.114 : width < 510 ? 0.275 : 0.255 );
        // Allow for the label of the longest directed link between the planets.
        const radius = Math.min(
            width * ( portrait ? 0.18 : 0.134 ),
            height * ( portrait ? 0.127 : 0.185 ),
            portrait ? height * 0.25 - 42 : Math.max( 24, offset - 49 ),
        );
        for ( const [ id, sign ] of [
            [ from, -1 ],
            [ to, 1 ],
        ] ) {
            const z = sign * radius * 0.55;
            const scale = 1 - z / d;
            const position = [
                sign * offset * scale,
                -sign * height * ( portrait ? 0.25 : 0.124 ) * scale,
                z,
            ];
            const planet = atlas.planets.get( id );
            const body = bodyFor( planet, position, radius * ratio( planet ) * scale );
            layout.bodies.push( body );
            const site = view.ends?.find( ( end ) => end.planet === planet )?.current;
            if ( !site ) continue;
            const normal = [ sign * 0.11, 0.18, Math.sqrt( 1 - 0.11 ** 2 - 0.18 ** 2 ) ];
            layout.sites.push( {
                site,
                planet,
                key: id + '/' + site.code,
                center: position,
                normal,
                position: normal.map( ( n ) => n * body.radius ),
                size: body.radius * 0.218,
            } );
        }
    } else if ( view.level === 'system' ) {
        const extent = Math.min( Math.max( width, height ) * 0.396, Math.min( width, height ) * 0.707 );
        orbitLayout( layout, view.system, [ 0.5, 0.5, 0 ], extent, 0, true );
    } else {
        const systems = [ ...( view.timeline?.systems || atlas.systems ) ].sort(
            ( a, b ) => b.planets.length - a.planets.length,
        );
        const slots = starPositions( systems.length, width < height );
        const roomy = view.subset && systems.length < 5;
        for ( const [ i, system ] of systems.entries() ) {
            const [ u, v ] = slots[ i ];
            const distance = Math.min(
                ...slots.map( ( [ x, y ], j ) =>
                    i === j ? Infinity : Math.hypot( width * ( u - x ), height * ( v - y ) ),
                ),
            );
            const extent =
                Math.min(
                    width * Math.min( u, 1 - u ) * 0.91,
                    height * Math.min( v, 1 - v ) * 1.13,
                    distance * 0.492,
                    Math.max( width, height ) * ( roomy ? 0.197 : 0.17 ),
                    height < 450 ? height * ( roomy ? 0.19 : 0.15 ) : Infinity,
                ) *
                ( 0.81 + 0.19 * Math.sqrt( system.planets.length / systems[ 0 ].planets.length ) );
            orbitLayout( layout, system, slots[ i ], extent, i, false );
        }
    }
    if ( view.timeline ) {
        // Assign the orbits before applying the cutoff. Existing planets stay
        // still when a new paper or research area enters the map.
        const { visible, counts, arrivals } = view.timeline;
        layout.orbits = layout.orbits.filter( ( orbit ) => visible.has( orbit.id ) );
        layout.bodies = layout.bodies.filter( ( body ) => {
            if ( body.system ) {
                body.firstYear =
                    view.subset?.firstYears.get( body.system.name ) ??
                    body.system.planets[ 0 ].paper.year;
                body.count = counts.get( body.system.name );
                body.match = body.system.planets.some( ( p ) => visible.has( p.id ) && p.matches );
                body.inactive = !body.count;
                return true;
            }
            body.fresh = arrivals.has( body.planet.id );
            return visible.has( body.planet.id );
        } );
    }
    return layout;
}

export function projectedBodies( layout, camera ) {
    const d = cameraDistance( layout.width, layout.height );
    const points = layout.bodies.map( ( body ) => {
        const point = project( body.position, layout, camera );
        if ( body.tag ) point.tag = project( body.tag, layout, camera );
        const r = body.radius * point.scale;
        const minimum = body.system && !body.letter && layout.level !== 'system' ? 21 : 12.5;
        // The product of a ray's two intersection distances equals the
        // squared tangent length. It orders overlapping spheres from the
        // camera even when their radii differ. Drop the common d squared.
        const [ x, y, z ] = body.position;
        const depth = x * x + y * y + z * z - 2 * d * point.z - body.radius * body.radius;
        return { ...body, ...point, r, depth, layer: 1, hit: Math.max( r + 3, minimum ) };
    } );
    // On a dense overview, an enlarged target must never cover its neighbor's center.
    // Each planet also has a full-sized button in the system list and search dialog.
    for ( let i = 0; i < points.length; i++ ) {
        const a = points[ i ];
        for ( let j = i + 1; j < points.length; j++ ) {
            const b = points[ j ];
            // Keep the keyboard and reading order independent of the camera.
            if ( a.depth < b.depth ) a.layer++;
            else b.layer++;
            // A tap can round down to the previous pixel. WebKit can also
            // include the next pixel of a transformed child. On a dense rim,
            // divide the gap almost equally so each visible disk owns its center.
            const gap = Math.hypot( a.x - b.x, a.y - b.y );
            const limit = layout.dense ? 0.59 * gap : Math.min( 0.86 * gap, gap - 2 );
            a.hit = Math.max( a.r, Math.min( a.hit, limit ) );
            b.hit = Math.max( b.r, Math.min( b.hit, limit ) );
        }
    }
    return points;
}

// Keep all worlds on the map at every scale. On a small screen the
// innermost orbits are closer than a fingertip. Offer the whole system as one
// target until the reader zooms in or opens the system.
export function mapTargets( layout, camera, points, showIds = false ) {
    if ( layout.level !== 'galaxy' || Math.min( layout.width, layout.height ) * camera.zoom >= 480 )
        return points;
    // The attached ID supplies a separate 24 px target. Keep each planet's
    // own hit area close to the globe where adjacent centers round to the
    // same device pixel in a short landscape viewport.
    if ( showIds ) return points.map( ( p ) => ( { ...p, hit: Math.max( p.r, p.hit * 0.7 ) } ) );
    const stars = points.filter( ( p ) => p.system );
    return stars.map( ( star ) => {
        const gap = Math.min(
            ...stars.filter( ( s ) => s !== star ).map( ( s ) => Math.hypot( star.x - s.x, star.y - s.y ) ),
        );
        const hit = Math.max( 22, Math.min( gap * 0.46, star.extent * star.scale ) );
        return { ...star, hit, grouped: true };
    } );
}

// Trace the segment from the eye to the building. A point can face the
// camera on its own planet while a second planet blocks the view.
function occludedByPlanet( bodies, planet, eye, target ) {
    if ( bodies.length < 2 ) return false;
    const dx = target[ 0 ] - eye[ 0 ];
    const dy = target[ 1 ] - eye[ 1 ];
    const dz = target[ 2 ] - eye[ 2 ];
    const length2 = dx * dx + dy * dy + dz * dz;
    return bodies.some( ( body ) => {
        if ( body.planet === planet || body.inactive ) return false;
        const x = body.position[ 0 ] - eye[ 0 ];
        const y = body.position[ 1 ] - eye[ 1 ];
        const z = body.position[ 2 ] - eye[ 2 ];
        const t = clamp( ( x * dx + y * dy + z * dz ) / length2, 0, 1 );
        return ( x - dx * t ) ** 2 + ( y - dy * t ) ** 2 + ( z - dz * t ) ** 2 < body.radius ** 2;
    } );
}

export function projectedSites( layout, camera ) {
    if ( !layout.sites.length ) return [];
    const d = cameraDistance( layout.width, layout.height );
    const horizontal = d * Math.cos( camera.pitch );
    const eye = [
        -horizontal * Math.sin( camera.yaw ),
        d * Math.sin( camera.pitch ),
        horizontal * Math.cos( camera.yaw ),
    ];
    if ( layout.landed )
        return layout.sites.map( ( plot ) => {
            const target = districtTarget( plot, layout.sites, eye );
            const centerPoint = target || plot.centerPoint;
            const point = project( centerPoint, layout, camera );
            const base = project( plot.position, layout, camera );
            return {
                ...plot,
                ...point,
                centerPoint,
                base,
                r: plot.size * point.scale,
                visible: !!target,
            };
        } );
    if ( layout.level === 'surface' && !layout.mention ) {
        const radius = layout.bodies[ 0 ].radius;
        const plots = layout.sites.map( ( plot ) => {
            const [ x, y, z ] = plot.normal;
            const cosine = ( eye[ 0 ] * x + eye[ 1 ] * y + eye[ 2 ] * z ) / d;
            const target = orbitalTarget( plot, layout.sites, eye, radius, d, cosine );
            const centerPoint = target || plot.position;
            const point = project( centerPoint, layout, camera );
            return {
                ...plot,
                ...point,
                centerPoint,
                cosine,
                r: plot.size * point.scale,
                visible: !!target,
            };
        } );
        // A far roof can peek above the horizon in the same place as a
        // nearer building. Only mark that roof if its target is distinct.
        for ( const p of plots ) {
            if ( !p.visible || p.cosine >= 0 ) continue;
            p.visible = !plots.some(
                ( q ) =>
                    q.visible &&
                    q.cosine > p.cosine &&
                    Math.hypot( q.x - p.x, q.y - p.y ) < Math.max( 24, ( p.r + q.r ) * 1.12 ),
            );
        }
        return plots;
    }
    return layout.sites.map( ( site ) => {
        // The site is in coordinates relative to its own planet.
        const center = site.center || [ 0, 0, 0 ];
        const target = site.position.map(
            ( p, i ) => center[ i ] + p + site.normal[ i ] * site.size * buildingHitHeight,
        );
        const point = project( target, layout, camera );
        const [ nx, ny, nz ] = site.normal;
        const facing =
            nx * ( eye[ 0 ] - center[ 0 ] ) + ny * ( eye[ 1 ] - center[ 1 ] ) + nz * ( eye[ 2 ] - center[ 2 ] );
        const radius = Math.hypot( ...site.position );
        return {
            ...site,
            ...point,
            r: site.size * point.scale,
            visible:
                facing > radius + d * 0.06 &&
                !occludedByPlanet( layout.bodies, site.planet, eye, target ),
        };
    } );
}
