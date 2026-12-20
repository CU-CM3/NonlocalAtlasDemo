import { groupHeaderHeight, groupInset, paperGroupLayout } from '../paper-groups.js';
import { boundsOf, subgraphLayout } from '../paper-network.js';
import { yearAxisTicks } from '../year-axis.js';
import { cameraDistance, clamp, homeCamera, projectedBodies, sceneLayout } from './layout.js';

const mix = ( a, b, t ) => a + ( b - a ) * t;
const ramp = ( t ) => clamp( t, 0, 1 );

// Keep the keyboard order stable as papers move between the three maps.
export function orbitKey( atlas, planet, key ) {
    const area = atlas.areas.get( planet.system );
    const ring = area.planets.indexOf( planet );
    const count = area.planets.length;
    if ( key === 'Home' ) return area.planets[ 0 ];
    if ( key === 'End' ) return area.planets[ count - 1 ];
    if ( key === 'ArrowRight' ) return area.planets[ ( ring + 1 ) % count ];
    if ( key === 'ArrowLeft' ) return area.planets[ ( ring + count - 1 ) % count ];
    if ( key !== 'ArrowUp' && key !== 'ArrowDown' ) return;
    const n = atlas.systems.length;
    const step = key === 'ArrowDown' ? 1 : -1;
    const next = atlas.systems[ ( atlas.systems.indexOf( area ) + n + step ) % n ];
    return next.planets[ Math.min( ring, next.planets.length - 1 ) ];
}

// The standard 2D map retains each paper's slot during a search. The 3D
// year view packs the current selection and retains the full time scale.
function cardGrid( atlas, papers, subset, w, h ) {
    const grid = subset
        ? subgraphLayout( [ ...atlas.items.values() ], w, h )
        : paperGroupLayout( papers, w < 700 && w < h );
    const groups = [];
    for ( const group of grid.groups ) {
        const ids = group.paperIds.filter( ( id ) => atlas.items.has( id ) );
        if ( !ids.length ) continue;
        const frame = boundsOf( ids.map( ( id ) => grid.positions.get( id ) ) );
        groups.push( {
            name: group.name,
            x: frame.x - groupInset,
            y: frame.y - groupHeaderHeight,
            w: frame.w + 2 * groupInset,
            h: frame.h + groupHeaderHeight + groupInset,
        } );
    }
    return { groups, positions: grid.positions };
}

function centered( { groups, positions } ) {
    const { x, y, w, h } = boundsOf( groups );
    function offset( box ) {
        return { ...box, x: box.x - x - w / 2, y: box.y - y - h / 2 };
    }
    const areas = new Map( groups.map( ( g ) => [ g.name, offset( g ) ] ) );
    const cards = new Map( [ ...positions ].map( ( [ id, box ] ) => [ id, offset( box ) ] ) );
    return { w, h, areas, cards };
}

export function formationLayout( atlas, papers, subset, width, height ) {
    const flat = centered( cardGrid( atlas, papers, subset, width, height ) );
    const grid = centered( paperGroupLayout( [ ...atlas.items.values() ], width < height ) );
    const years = papers.map( ( p ) => p.year );
    const first = Math.min( ...years );
    const last = Math.max( ...years );
    const layout = sceneLayout( atlas, { level: 'galaxy' }, width, height );
    const destination = new Map(
        projectedBodies( layout, homeCamera ).map( ( point ) => [ point.key, point ] ),
    );
    layout.formation = { flat, grid, first, last, destination };
    return layout;
}

// Keep the default year camera in PaperSpace. Interpolate its yaw and
// pitch while lifting the papers from their original card centers.
function volume( width, height, { flat, grid, first, last }, t ) {
    const yaw = -0.32 * t;
    const pitch = mix( Math.PI / 2, 0.72, t );
    const cy = Math.cos( yaw ),
        sy = Math.sin( yaw );
    const cp = Math.cos( pitch ),
        sp = Math.sin( pitch );
    const w = mix( flat.w, grid.w, t );
    const h = mix( flat.h, grid.h, t );
    const depth = Math.max( grid.w, grid.h ) * 0.38 * t;
    const spanX = w * cy - h * sy;
    const spanY = ( h * cy - w * sy ) * sp + depth * cp;
    // Reserve the space beside the year axis only as it comes into view.
    const scale = Math.min(
        Math.max( 1, width - mix( 34, 84, t ) ) / spanX,
        Math.max( 1, height - mix( 36, 42, t ) ) / spanY,
    );
    function at( x, y, z = 0 ) {
        const forward = x * sy + y * cy;
        const rise = z - depth / 2;
        return {
            x: width / 2 + ( x * cy - y * sy ) * scale,
            y: height / 2 + ( forward * sp - rise * cp ) * scale,
            z: ( forward * cp + rise * sp ) * scale,
        };
    }
    function box( a, b ) {
        const x = mix( a.x, b.x, t );
        const y = mix( a.y, b.y, t );
        const width = mix( a.w, b.w, t );
        const height = mix( a.h, b.h, t );
        const center = ( z ) => at( x + width / 2, y + height / 2, z );
        const corners = [ at( x, y ), at( x + width, y ), at( x + width, y + height ), at( x, y + height ) ];
        return { center, corners: corners.map( ( p ) => p.x + ',' + p.y ).join( ' ' ) };
    }
    function place( planet ) {
        const a = flat.cards.get( planet.id );
        const b = grid.cards.get( planet.id );
        const card = box( a, b );
        const z = first === last ? 0 : ( depth * ( planet.paper.year - first ) ) / ( last - first );
        const r = clamp( a.h * scale * mix( 0.244, 0.164, t ), 2.7, mix( 24, 15, t ) );
        return { ...card.center( z ), r, foot: card.center( 0 ), pad: card.corners };
    }
    const areas = [];
    for ( const [ name, group ] of grid.areas ) {
        const a = flat.areas.get( name );
        const plate = box( a, group );
        const font = Math.min(
            13,
            groupHeaderHeight * scale * 0.83,
            ( a.w * scale - 10 ) / ( name.length * 0.54 ),
        );
        areas.push( {
            name,
            corners: plate.corners,
            title: at( a.x + a.w / 2, a.y + groupHeaderHeight / 2 ),
            font,
            width: a.w * scale,
        } );
    }
    const start = at( -w / 2, -h / 2, 0 );
    const end = first === last ? start : at( -w / 2, -h / 2, depth );
    const len = start.y - end.y;
    const ticks = yearAxisTicks( first, last, len ).map( ( year ) => ( {
        year,
        y: first === last ? start.y : start.y - ( len * ( year - first ) ) / ( last - first ),
    } ) );
    return { place, areas, axis: { start, end, ticks } };
}

// Invert the perspective divide. This keeps the in-scene spheres, the
// projected chart and their accessible labels on exactly the same centers.
function motion( layout, start, end, u ) {
    const { width, height } = layout;
    const d = cameraDistance( width, height );
    const dx = end.x - start.x;
    const dy = end.y - start.y;
    const angle = ( end.seed % 2 ? 1 : -1 ) * u * ( 1 - u ) * 0.32;
    const x = clamp( start.x + dx * u - dy * angle, 10, width - 10 );
    const y = clamp( start.y + dy * u + dx * angle, 10, height - 10 );
    const z = mix( start.z, end.z, u );
    const factor = 1 - z / d;
    const position = [ ( x - width / 2 ) * factor, ( height / 2 - y ) * factor, z ];
    return { position, radius: mix( start.r, end.r, u ) * factor };
}

export function formationFrame( layout, progress ) {
    const { width, height, formation } = layout;
    const lift = ramp( progress / 100 );
    const u = ramp( progress / 100 - 1 );
    const charts = volume( width, height, formation, lift );
    const orbitGain = ramp( ( u - 0.53 ) / 0.47 );
    const plates = 1 - ramp( u / 0.43 );
    const axis = ramp( ( lift - 0.37 ) / 0.63 ) * plates;
    const cards = 1 - ramp( lift / 0.74 );
    const placements = new Map();
    const bodies = layout.bodies.map( ( body ) => {
        if ( body.system ) {
            const radius = body.radius * orbitGain;
            placements.set( body.key, { position: body.position, radius } );
            return { ...body, radius, inactive: !orbitGain };
        }
        const end = formation.destination.get( body.key );
        const start = charts.place( body.planet );
        const move = u === 1 ? body : motion( layout, start, end, u );
        placements.set( body.key, move );
        return { ...body, ...move, foot: start.foot, pad: start.pad };
    } );
    const points = projectedBodies( { ...layout, bodies }, homeCamera );
    return {
        points,
        areas: charts.areas,
        axis: charts.axis,
        fade: { plates, cards, axis, titles: 1 - ramp( lift / 0.22 ) },
        pose: { ...homeCamera, placements, orbitGain },
    };
}
