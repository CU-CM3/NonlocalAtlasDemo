import { reliefChart } from './chart.js';
import { mix, unit } from './flightProjection.js';
import { coordinates, geography, hemispherePoint } from './geography.js';
import { greatCircle } from './globeRuler.js';
import { seedFor } from './worlds.js';

function position( { x, y } ) {
    return Math.round( x * 10000 ) / 100 + ' ' + Math.round( y * 10000 ) / 100;
}

// The terrain grid contains both 90° meridians. Every land polygon
// belongs to one side. Points on the meridians occur on both rims.
function relief( chart, side ) {
    const points = chart.points.map( ( p ) =>
        side * p[ 2 ] < -1e-9 ? null : position( hemispherePoint( p, side ) ),
    );
    function path( cells, closed ) {
        let d = '';
        for ( const cell of cells ) {
            if ( cell.some( ( i ) => points[ i ] === null ) ) continue;
            d += 'M' + cell.map( ( i ) => points[ i ] ).join( ' ' );
            if ( closed ) d += 'Z';
        }
        return d;
    }
    return { land: path( chart.land, true ), ice: path( chart.ice, true ), grid: path( chart.grid ) };
}

export function hemisphereMaps( planet ) {
    const chart = reliefChart( seedFor( planet.id ) );
    const plots = new Map();
    const { normals } = geography( planet );
    for ( const [ i, site ] of planet.sites.entries() ) {
        const normal = normals[ i ];
        plots.set( site, {
            key: site.code,
            normal,
            ...hemispherePoint( normal ),
            ...coordinates( normal ),
        } );
    }
    const faces = [ 1, -1 ].map( ( side ) => ( { side, ...relief( chart, side ) } ) );
    return { faces, plots };
}

// Draw the same shortest arc as the 3D ruler. The chord between samples
// cuts z = 0 on that great circle. Normalize the crossing to the rim,
// then show it on both maps without drawing a line across the gap.
export function hemisphereArc( from, to ) {
    const { angle, at } = greatCircle( { sites: [ from, to ] } );
    const runs = new Map();
    let previous;
    function add( point, side, rim = false ) {
        const p = hemispherePoint( point, side );
        if ( !runs.has( side ) ) runs.set( side, { path: '', samples: [] } );
        const part = runs.get( side );
        part.samples.push( p );
        part.path += ( part.path ? ' ' : 'M' ) + position( p );
        if ( rim ) part.rim = p;
    }
    const steps = Math.max( 1, Math.ceil( ( angle * 180 ) / Math.PI ) );
    for ( let i = 0; i <= steps; i++ ) {
        const point = at( ( angle * i ) / steps );
        const back = point[ 2 ] < 0;
        const side = back ? -1 : 1;
        if ( previous && previous[ 2 ] < 0 !== back ) {
            const hit = unit( mix( previous, point, Math.abs( point[ 2 ] ), Math.abs( previous[ 2 ] ) ) );
            add( hit, -side, true );
            add( hit, side, true );
        }
        add( point, side );
        previous = point;
    }
    return runs;
}

export function coordinateLabel( plot ) {
    function degrees( value, plus, minus ) {
        const direction = Math.abs( value ) < 0.05 ? '' : value < 0 ? minus : plus;
        return Math.abs( value ).toFixed( 1 ) + '°' + direction;
    }
    return degrees( plot.latitude, 'N', 'S' ) + ' · ' + degrees( plot.longitude, 'E', 'W' );
}

// Build the same pins and arc for the interactive controls and for a
// standalone vector map. The general map has no selected endpoints.
export function hemispherePanels( maps, selection ) {
    const rows = selection
        ? [ { site: selection.from }, ...selection.rows ]
        : Array.from( maps.plots.keys(), ( site ) => ( { site } ) );
    const arc = selection
        ? hemisphereArc( maps.plots.get( selection.from ), maps.plots.get( selection.to ) )
        : new Map();
    const pins = rows.map( ( item, i ) => ( {
        ...item,
        ...maps.plots.get( item.site ),
        index: i - 1,
        selected: item.site === selection?.from || item.site === selection?.to,
    } ) );
    return maps.faces.map( ( face ) => {
        const markers = pins.filter( ( p ) => p.side === face.side );
        const route = arc.get( face.side );
        const leaders = labelsBesideArc( markers, route );
        return { face, markers, route, leaders, scale: 100 / 244 };
    } );
}

const extent = ( a, b ) => Math.max( Math.abs( a.x - b.x ), Math.abs( a.y - b.y ) );
const overlap = ( a, b ) => Math.abs( a.x - b.x ) < 0.248 && Math.abs( a.y - b.y ) < 0.223;

// A line hidden under a third code could look like a different connection.
// Move only the label. The point and its touch target stay at the exact
// coordinates. Distances below use the radius of a map as one unit.
export function labelsBesideArc( pins, route ) {
    const placements = new Map();
    if ( !route ) return placements;
    const samples = [ ...route.samples ];
    if ( route.rim ) {
        for ( const t of [ 1.07, 1.15, 1.2 ] ) samples.push( { x: route.rim.x * t, y: route.rim.y * t } );
    }
    const clear = ( p ) => !samples.some( ( s ) => extent( p, s ) < 0.148 );
    const distance = ( a, b ) => Math.hypot( a.x - b.x, a.y - b.y );
    const choices = [];
    for ( const p of pins ) {
        if ( p.selected || clear( p ) ) continue;
        const nearest = samples.reduce( ( a, b ) => ( distance( a, p ) < distance( b, p ) ? a : b ) );
        const available = [];
        for ( let k = 0; k < 8; k++ ) {
            const d = 0.195 + k * 0.025;
            for ( let i = 0; i < 48; i++ ) {
                const angle = ( i * Math.PI ) / 24;
                const u = Math.cos( angle ),
                    v = Math.sin( angle );
                const x = p.x + d * u,
                    y = p.y + d * v;
                if ( Math.max( Math.abs( x ), Math.abs( y ) ) > 1.045 ) continue;
                const q = { x, y };
                if ( !clear( q ) || pins.some( ( b ) => p !== b && overlap( b, q ) ) ) continue;
                // Prefer a short leader directed away from the arc.
                const away = u * ( p.x - nearest.x ) + v * ( p.y - nearest.y );
                const outside = Math.max( 0, Math.hypot( x, y ) - 1 );
                const score = d + 0.17 * outside - 0.23 * away + ( away < 0 ? 0.085 : 0 );
                available.push( { x, y, score } );
            }
        }
        choices.push( { p, available: available.sort( ( a, b ) => a.score - b.score ) } );
    }
    // Give the most constrained labels first choice. Keep the order
    // stable when a reader swaps the two endpoints.
    choices.sort(
        ( a, b ) => a.available.length - b.available.length || a.p.key.localeCompare( b.p.key ),
    );
    const taken = [];
    for ( const { p, available } of choices ) {
        const q = available.find( ( spot ) => !taken.some( ( b ) => overlap( b, spot ) ) );
        if ( !q ) continue;
        taken.push( q );
        placements.set( p, q );
    }
    return placements;
}
