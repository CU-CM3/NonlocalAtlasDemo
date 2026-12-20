// Leave an avenue between the two sections. A shorter row is centered
// within its own section. Empty parcels never stand in for missing results.
const rowStep = 1.35;
const avenue = 0.32;
const radius = 0.305;

// The raised slabs use local coordinates in units of foundation radii.
export function platformEdge( inset = 0, section = 'theory' ) {
    const a = 1.52 - inset;
    if ( section === 'numerical' ) {
        return Array.from( { length: 64 }, ( _, i ) => {
            const angle = ( Math.PI * i ) / 32;
            return [ a * Math.cos( angle ), a * Math.sin( angle ) ];
        } );
    }
    const b = 1.82 - inset;
    const cut = 0.35 - inset * ( 2 - Math.SQRT2 );
    return [
        [ -a + cut, -b ],
        [ a - cut, -b ],
        [ a, -b + cut ],
        [ a, b - cut ],
        [ a - cut, b ],
        [ -a + cut, b ],
        [ -a, b - cut ],
        [ -a, -b + cut ],
    ];
}

// Distance from the deck in lot units. Follow the round cutout below a
// dish so that its shadow does not leave square corners on the shore.
export function platformGap( x, z, section ) {
    const a = 1.52 * radius;
    if ( section === 'numerical' ) return Math.hypot( x, z ) - a;
    const dx = Math.abs( x ) - a;
    const dz = Math.abs( z ) - 1.82 * radius;
    return Math.max( dx, dz, ( dx + dz + 0.35 * radius ) * Math.SQRT1_2 );
}

function bounds( lots, section ) {
    const block = lots.filter( ( lot ) => lot.site.section === section );
    if ( !block.length ) return [];
    const x = block.map( ( p ) => p.x );
    const z = block.map( ( p ) => p.z );
    const a = Math.min( ...x ),
        b = Math.max( ...x );
    const c = Math.min( ...z ),
        d = Math.max( ...z );
    return [ [ ( a + b ) / 2, ( c + d ) / 2, ( b - a ) / 2 + 0.4, ( d - c ) / 2 + 0.46 ] ];
}

function blocks( entries ) {
    if ( !entries.length ) return [ { width: 0, depth: 0, lots: [] } ];
    const options = [];
    for ( let columns = 1; columns <= entries.length; columns++ ) {
        const rows = Math.ceil( entries.length / columns );
        if ( columns !== Math.ceil( entries.length / rows ) ) continue;
        const lots = [];
        for ( let row = 0; row < rows; row++ ) {
            const start = Math.round( ( row * entries.length ) / rows );
            const end = Math.round( ( ( row + 1 ) * entries.length ) / rows );
            for ( let i = start; i < end; i++ )
                lots.push( {
                    site: entries[ i ],
                    x: i - ( start + end - 1 ) * 0.5,
                    z: ( row - ( rows - 1 ) * 0.5 ) * rowStep,
                } );
        }
        options.push( { width: columns, depth: rows * rowStep, lots } );
    }
    return options;
}

function place( first, second, beside ) {
    const street = second.width ? avenue : 0;
    const width = beside
        ? first.width + second.width + street
        : Math.max( first.width, second.width );
    const depth = beside
        ? Math.max( first.depth, second.depth )
        : first.depth + second.depth + street;
    const shift = ( block, sign ) =>
        block.lots.map( ( { site, x, z } ) => ( {
            site,
            x: x + ( beside ? ( sign * ( width - block.width ) ) / 2 : 0 ),
            z: z + ( beside ? 0 : ( sign * ( depth - block.depth ) ) / 2 ),
        } ) );
    return { width, depth, lots: [ ...shift( first, -1 ), ...shift( second, 1 ) ] };
}

// Adjacent decks share short steel walkways. Keep the avenue between
// theory and numerical work open. Only the lot geometry determines the
// walkways. A citation or a check never adds one.
function walkways( lots ) {
    const spans = [];
    const width = 0.176;
    for ( const [ i, a ] of lots.entries() ) {
        for ( const b of lots.slice( i + 1 ) ) {
            if ( a.site.section !== b.site.section ) continue;
            const dx = Math.abs( a.x - b.x ),
                dz = Math.abs( a.z - b.z );
            const across = dz < 0.001 && Math.abs( dx - 1 ) < 0.001;
            if ( !across && ( Math.abs( dz - rowStep ) > 0.001 || dx > 0.501 ) ) continue;
            // The end rests inside the bevel, even when one row is half
            // a lot behind the next and the two platforms are circular.
            const round = a.site.section === 'numerical';
            const offset = ( ( across ? dz : dx ) + width ) / 2;
            const reach = round
                ? Math.sqrt( ( radius * 1.52 ) ** 2 - offset ** 2 )
                : radius * ( across ? 1.52 : 1.82 );
            spans.push( {
                x: ( a.x + b.x ) / 2,
                z: ( a.z + b.z ) / 2,
                across,
                width,
                length: ( across ? dx : dz ) - 2 * ( reach - 0.055 ),
            } );
        }
    }
    return spans;
}

const tower = ( site ) => site.building.shape === 'tower';

// At street level, an antenna or a roof can pass in front of a neighboring
// building. Move its target up the facade only as far as the roof. Keep a
// completely hidden plot available in the panel instead of marking the roof
// of the wrong building. Each pair below gives a radius and a height.
const towerMass = [
    [ 0.86, 0.92 ],
    [ 0.6, 1.58 ],
    [ 0.5, 1.96 ],
    [ 0.37, 2.06 ],
    [ 0.11, 2.13, 0.169, -0.052 ],
    [ 0.068, 2.47, 0.169, -0.052 ],
];
const pairedMass = [ ...towerMass, [ 0.11, 2.13, -0.169, 0.052 ], [ 0.068, 2.47, -0.169, 0.052 ] ];
const hallMass = [ [ 0.81, 1.32 ] ];
const dishMass = [
    [ 0.74, 1.59 ],
    [ 0.089, 1.68, -0.172, 0.357 ],
];

function plotMass( site ) {
    if ( site.section === 'numerical' ) return dishMass;
    if ( site.building.design === 'paired' ) return pairedMass;
    return tower( site ) ? towerMass : hallMass;
}

function exposedHeight( plot, sites, [ ex, ey, ez ], x, z ) {
    const y = plot.centerPoint[ 1 ];
    const dx = ex - x,
        dz = ez - z;
    const length2 = dx * dx + dz * dz;
    if ( ey - y > Math.sqrt( length2 ) ) return y;
    let level = y;
    for ( const other of sites ) {
        if ( plot === other ) continue;
        const { size, position, site } = other;
        for ( const [ radius, height, side = 0, front = 0 ] of plotMass( site ) ) {
            const top = height * size;
            if ( level >= top ) continue;
            const a = position[ 0 ] + side * size - x;
            const b = position[ 2 ] + front * size - z;
            const t = ( dx * a + dz * b ) / length2;
            if ( t <= 0 || t >= 1 ) continue;
            const chord2 = ( radius * size ) ** 2 - ( a - t * dx ) ** 2 - ( b - t * dz ) ** 2;
            if ( chord2 < 0 ) continue;
            const near = t - Math.sqrt( chord2 / length2 );
            level = Math.max( level, ( top - ey * near ) / ( 1 - near ) );
        }
    }
    return level;
}

export function districtTarget( plot, sites, eye ) {
    const { site, size, centerPoint } = plot;
    const [ x, y, z ] = centerPoint;
    const level = exposedHeight( plot, sites, eye, x, z );
    if ( level === y ) return centerPoint;
    if ( site.section === 'numerical' ) return level <= size * 1.08 ? [ x, level, z ] : undefined;
    const split = site.building.design === 'wings';
    const roof = size * ( tower( site ) ? 1.94 : 1.22 );
    if ( level <= ( split ? size * 1.05 : roof ) ) return [ x, level, z ];

    // A foreground antenna can cover only the center. Try either edge
    // of the roof. For a split roof aim at a wing, never at the gap.
    const dx = eye[ 0 ] - x,
        dz = eye[ 2 ] - z;
    const reach = ( size * 0.24 ) / Math.hypot( dx, dz );
    const u = split ? size * 0.345 : dz * reach;
    const v = split ? size * 0.167 : -dx * reach;
    const left = exposedHeight( plot, sites, eye, x - u, z - v );
    const right = exposedHeight( plot, sites, eye, x + u, z + v );
    if ( Math.min( left, right ) <= roof )
        return left < right ? [ x - u, left, z - v ] : [ x + u, right, z + v ];
}

function fit( plan, { width, height }, distance ) {
    // Look more steeply down for several rows. This keeps the tall spires
    // of the later rows below the foundations of the earlier ones.
    const rows = plan.depth / rowStep;
    const small = Math.max( 0, 1 - Math.min( width, height ) / 505 );
    const pitch = Math.min( 1.08, 0.53 + 0.153 * rows ) + small * 0.24;
    const sine = Math.sin( pitch );
    const cosine = Math.cos( pitch );
    const mx = width * ( 0.421 + small * 0.08 );
    const my = height * ( 0.417 + small * 0.08 );
    let unit = Infinity;
    // In units of one lot, projected distance = unit * offset / (1 - unit * depth / d).
    // Solve each boundary once, including the raised rear edge of a roof.
    function include( x, y, z ) {
        const depth = ( z * cosine + y * sine ) / distance;
        const offset = Math.max( x / mx, Math.abs( z * sine - y * cosine ) / my );
        if ( offset + depth > 0 ) unit = Math.min( unit, 1 / ( offset + depth ) );
    }
    for ( const { x, z, site } of plan.lots ) {
        const side = Math.abs( x );
        include( side + 0.48, 0, z + 0.58 );
        include( side + 0.48, 0, z - 0.58 );
        include( side + radius, 1.25 * radius, z - 0.19 );
        include( side + radius, 1.25 * radius, z + 0.19 );
        if ( tower( site ) ) include( side + 0.1, 2.49 * radius, z - 0.06 );
        if ( site.building.design === 'paired' ) include( side + 0.1, 2.49 * radius, z + 0.06 );
    }
    const depth = ( plan.depth - rowStep ) / 2;
    const far = 1 + ( depth * cosine * unit ) / distance;
    // Value the smaller buildings in the rear. A usable block needs space
    // for a code below each building, even on a short landscape screen.
    const score = ( unit / far ) * Math.min( 1, ( rowStep * sine ) / far );
    return { ...plan, pitch, unit, score };
}

export function districtLayout( layout, planet, distance ) {
    const theory = blocks( planet.sites.filter( ( row ) => row.section === 'theory' ) );
    const numerical = blocks( planet.sites.filter( ( row ) => row.section === 'numerical' ) );
    let best;
    for ( const a of theory ) {
        for ( const b of numerical ) {
            for ( const beside of a.width && b.width ? [ false, true ] : [ true ] ) {
                const plan = fit(
                    a.width ? place( a, b, beside ) : place( b, a, beside ),
                    layout,
                    distance,
                );
                if ( !best || plan.score > best.score ) best = plan;
            }
        }
    }
    const { width, depth, pitch, unit, lots } = best;
    const size = unit * radius;
    layout.landed = {
        planet,
        unit,
        width,
        depth,
        zones: [ ...bounds( lots, 'theory' ), ...bounds( lots, 'numerical' ) ],
        walkways: walkways( lots ),
        home: { x: 0, y: 0, yaw: 0, pitch, zoom: 1 },
    };
    layout.sites = lots.map( ( { site, x, z } ) => {
        const position = [ x * unit, 0, z * unit ];
        return {
            key: site.code,
            site,
            planet,
            position,
            size,
            normal: [ 0, 1, 0 ],
            centerPoint: [ position[ 0 ], size * ( tower( site ) ? 0.95 : 0.61 ), position[ 2 ] ],
        };
    } );
    return layout;
}
