import { paperGroupName } from '../paper-groups.js';
import { paperConnections } from '../paper-relations.js';

export function seedFor( text ) {
    let value = 7;
    for ( const char of text ) value = ( Math.imul( 31, value ) + char.codePointAt( 0 ) ) >>> 0;
    return value;
}

// Keep a world's relief recognizable between orbit, comparisons and the ground.
// These shapes distinguish planets and carry no research or status information.
export const geology = { ocean: 0, bands: 1, ice: 2, plateau: 3 };
export function terrainFor( seed ) {
    switch ( seed % 8 ) {
        case 1:
        case 2:
            return geology.ice;
        case 3:
            return geology.bands;
        case 6:
            return geology.plateau;
        default:
            return geology.ocean;
    }
}

// Both renderers use the same lattice and terrain seed. Keep the projected
// coastlines in place if the browser loses its WebGL context during a visit.
export const terrainSeed = ( seed ) => ( seed % 641 ) * 0.19;
export function terrainLattice() {
    let state = 17331;
    const field = new Uint8Array( 256 * 256 );
    for ( let i = 0; i < field.length; i++ ) {
        state = Math.imul( state, 1664525 ) + 1013904223;
        field[ i ] = state >>> 24;
    }
    return field;
}

export function ringOrientation( seed, layout ) {
    const low = layout.level === 'surface' || layout.sites.length > 0;
    return {
        tilt: low ? -1.085 : 1.235,
        roll: ( seed % 3 === 0 ? -1 : 1 ) * ( low ? 0.13 : 0.22 ),
    };
}

export function ringVisibility( layout, pose ) {
    if ( layout.level !== 'surface' && layout.level !== 'result-path' ) return 1;
    // Hide the ring on descent so it cannot pass in front of a building.
    return Math.max( 0, Math.min( 1, ( 1.8 - pose.zoom ) / 0.65, ( 0.6 - Math.abs( pose.pitch ) ) / 0.45 ) );
}

// Sea, land and ice give a paper a recognizable surface. They carry no evaluation.
const biomes = [
    [ '#0a4079', '#45897a', '#cafbff' ],
    [ '#601f1a', '#d57540', '#ffe6bd' ],
    [ '#1f4e78', '#76bad3', '#ecffff' ],
    [ '#533449', '#dfaa81', '#fff5cc' ],
    [ '#10354f', '#33acb5', '#cefff8' ],
    [ '#301c5c', '#a46dca', '#e7e5ff' ],
    [ '#253066', '#ce8869', '#ffdebc' ],
    [ '#244954', '#c2af80', '#fdf1d3' ],
];

// Color the complete public graph before applying filters. Linked papers often
// appear side by side, so give their planets different terrain when possible.
export function planetSurfaces( data ) {
    const neighbors = new Map( data.papers.map( ( p ) => [ p.id, new Set() ] ) );
    for ( const { from, to } of paperConnections( data ) ) {
        neighbors.get( from )?.add( to );
        neighbors.get( to )?.add( from );
    }
    const papers = [ ...data.papers ].sort(
        ( a, b ) => neighbors.get( b.id ).size - neighbors.get( a.id ).size || a.id.localeCompare( b.id ),
    );
    const surfaces = new Map();
    const local = new Map();
    for ( const paper of papers ) {
        const area = paperGroupName( paper );
        if ( !local.has( area ) ) local.set( area, new Set() );
        const used = local.get( area );
        const avoid = new Set( [ ...neighbors.get( paper.id ) ].map( ( id ) => surfaces.get( id ) ) );
        const start = seedFor( paper.id ) % biomes.length;
        const choices = [ ...biomes.slice( start ), ...biomes.slice( 0, start ) ].filter(
            ( biome ) => !avoid.has( biome ),
        );
        const surface = choices.find( ( biome ) => !used.has( biome ) ) || choices[ 0 ] || biomes[ start ];
        used.add( surface );
        surfaces.set( paper.id, surface );
    }
    return surfaces;
}
