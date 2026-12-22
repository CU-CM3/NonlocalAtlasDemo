import { systemDirection, systemFlows } from './atlas.js';
import { relativeSizes } from './planetSizes.js';

// The two sides can have very different sizes. Center each paper on its
// neighbors, then keep the order with the fewest crossings. Each paper pair
// has one vote, even when the Atlas has several records for the pair.
function align( order, other, neighbors ) {
    const center = ( id ) => {
        const ids = [ ...neighbors.get( id ) ];
        return ids.reduce( ( sum, key ) => sum + other.indexOf( key ), 0 ) / ids.length;
    };
    const rank = new Map( order.map( ( id ) => [ id, center( id ) ] ) );
    return order.slice().sort( ( a, b ) => rank.get( a ) - rank.get( b ) );
}

function cost( first, second, neighbors ) {
    let crossings = 0,
        spread = 0;
    const prior = [];
    for ( const [ i, id ] of first.entries() ) {
        const edges = [ ...neighbors.get( id ) ].map( ( key ) => second.indexOf( key ) );
        for ( const j of edges ) {
            for ( const k of prior ) if ( k > j ) crossings++;
            spread += ( ( i + 0.5 ) / first.length - ( j + 0.5 ) / second.length ) ** 2;
        }
        prior.push( ...edges );
    }
    // Break ties with shorter routes.
    return crossings * ( prior.length + 1 ) + spread;
}

function arrange( a, b, neighbors ) {
    let best = Infinity,
        pair = [ a, b ];
    for ( const start of [ 0, 1 ] ) {
        for ( const direction of [ 1, -1 ] ) {
            const sides = [ a, b ];
            if ( direction < 0 ) sides[ start ] = sides[ start ].slice().reverse();
            for ( let i = 0; i < 8; i++ ) {
                const j = ( i + start ) % 2;
                sides[ j ] = align( sides[ j ], sides[ 1 - j ], neighbors );
                const score = cost( ...sides, neighbors );
                if ( score < best ) {
                    best = score;
                    pair = sides.slice();
                }
            }
        }
    }
    return pair;
}

// Keep the paper positions fixed when a filter hides a line. A reverse
// address swaps A and B without changing the order of either orbit.
const bridges = new WeakMap();
export function betweenSystems( atlas, a, b ) {
    if ( !bridges.has( atlas ) ) bridges.set( atlas, new Map() );
    const cache = bridges.get( atlas );
    const first = atlas.systems.indexOf( a ),
        second = atlas.systems.indexOf( b );
    const key = first + '/' + second;
    if ( cache.has( key ) ) return cache.get( key );
    if ( first > second ) {
        const other = betweenSystems( atlas, b, a );
        cache.set( key, { ...other, sides: other.sides.slice().reverse() } );
        return cache.get( key );
    }
    const peers = new Map();
    const links = atlas.links.filter(
        ( { from, to } ) =>
            ( a.paperIds.includes( from ) && b.paperIds.includes( to ) ) ||
            ( b.paperIds.includes( from ) && a.paperIds.includes( to ) ),
    );
    for ( const { from, to } of links ) {
        if ( !peers.has( from ) ) peers.set( from, new Set() );
        if ( !peers.has( to ) ) peers.set( to, new Set() );
        peers.get( from ).add( to );
        peers.get( to ).add( from );
    }
    const members = ( system ) => system.paperIds.filter( ( id ) => peers.has( id ) );
    const order = arrange( members( a ), members( b ), peers );
    const sides = [ a, b ].map( ( system, i ) => ( {
        system,
        planets: order[ i ].map( ( id ) => atlas.planets.get( id ) ),
    } ) );
    cache.set( key, { sides, links, count: peers.size } );
    return cache.get( key );
}

export const directions = { forward: 'A → B', reverse: 'B → A', undirected: 'Undirected' };

// Keep all records for the layout. Count the three directions after the
// type filter so the reader can see how many links each choice will show.
export function bridgeSelection( atlas, a, b, filters, direction ) {
    const bridge = betweenSystems( atlas, a, b );
    const matches = bridge.links.filter( ( link ) => filters.has( link.type ) );
    const visible =
        direction === 'all'
            ? matches
            : matches.filter( ( link ) => systemDirection( link, a ) === direction );
    return { ...bridge, direction, visible, flow: systemFlows( matches, a ) };
}

// Face the two systems across a central band of links. A short landscape
// screen has more space for the planets along its top and bottom edges.
export function bridgeLayout( layout, bridge, distance, bodyFor ) {
    const { width, height, bodies } = layout;
    const span = Math.min( width, height );
    const count = Math.max( 1, ...bridge.sides.map( ( side ) => side.planets.length ) );
    const ratio = relativeSizes( bridge.sides.flatMap( ( side ) => side.planets ) );
    const vertical = width >= count * 26 + 8;
    const across =
        ( height >= count * 26 + 8 || height >= width ) && ( width >= height * 0.71 || !vertical );
    const band = across ? width : height;
    const length = across ? height : width;
    const step = ( length - 10 ) / count;
    // Stagger long rows when one slot is narrower than a three-character ID.
    const stagger = !across && step < 21;
    layout.stagger = stagger;
    const radius = Math.min(
        step * ( stagger ? 0.23 : 0.305 ),
        span * ( 0.037 + 0.126 / ( count + 1 ) ),
        span * 0.085,
    );
    const sun = Math.max( 7, Math.min( span * 0.042, 44 ) );
    const origin = Math.max( sun + ( band < 260 ? 5.5 : 7 ), band * 0.056 );
    layout.dense = step < 43 || span < 300;
    const text = stagger ? 10 : layout.dense ? 11 : span < 470 ? 12 : 14;
    const label = across ? text * 0.96 : text * 0.68;
    const offset =
        radius +
        label +
        Math.min( step * 0.15, band < 260 ? 4 : span < 320 ? 5 : span < 540 ? 8 : 12 );
    const inset = stagger ? 6 : 0;
    const inner = Math.max( band * 0.246, origin + sun + offset * 2 - radius + 1 + inset );
    const outer = Math.max( offset + label + 6 + inset, inner - band * ( stagger ? 0.085 : 0.128 ) );
    layout.sectors = [];
    layout.bridge = bridge;
    for ( const [ side, { system, planets } ] of bridge.sides.entries() ) {
        // Undo perspective at the initial view. After rotation each paper
        // moves with the same projected curve and its own ID.
        const position = ( u, v, z = 0 ) => {
            const s = 1 - z / distance;
            const d = ( side ? 1 : -1 ) * ( band / 2 - u ) * s;
            return across ? [ d, -v * s, z ] : [ v * s, -d, z ];
        };
        const letter = side ? 'B' : 'A';
        bodies.push( {
            key: 's-' + system.name,
            system,
            letter,
            members: planets,
            count: planets.length,
            color: system.color,
            radius: sun,
            position: position( origin, 0 ),
            tag: position( origin, sun + text + 5 ),
        } );
        const n = planets.length;
        const run = Math.min( length - 10, band * 1.63 + count * 9 );
        const at = ( t, back = 0 ) =>
            position(
                inner + ( outer - inner ) * t * t - back,
                t * run * 0.5,
                ( side ? -1 : 1 ) * span * t * 0.205,
            );
        if ( n ) {
            const end = Math.min( 0.985, 1 - 0.32 / n );
            const gap = radius + ( span < 320 ? 2.5 : span < 540 ? 4 : 7 );
            const points = Array.from( { length: 49 }, ( _, i ) => at( end * ( i / 24 - 1 ), gap ) );
            layout.sectors.push( { system, points } );
        }
        planets.forEach( ( planet, i ) => {
            const t = ( 2 * i + 1 ) / n - 1;
            const p = at( t );
            const r = radius * ratio( planet );
            const body = bodyFor( planet, p, r * ( 1 - p[ 2 ] / distance ) );
            // Split the space left by a smaller world evenly. Its ID
            // stays nearer to its own limb than to the star behind it.
            const tag = at( t, stagger ? offset + ( i % 2 ) * 16 : offset - ( radius - r ) / 2 );
            bodies.push( { ...body, tag } );
        } );
    }
}
