import {
    BufferAttribute,
    BufferGeometry,
    Color,
    Float32BufferAttribute,
    Mesh,
    PlaneGeometry,
    ShaderMaterial,
} from 'three';
import { seedFor, terrainFor, terrainSeed } from './worlds.js';
import { platformEdge } from './districts.js';
import { groundGrid } from './coast.js';
import { cameraDistance } from './layout.js';
import { groundLights } from './ground.js';
import { settlement } from './buildings.js';
import lattice from './lattice.glsl?raw';
import vertex from './landscape.vert?raw';
import fragment from './landscape.frag?raw';
import shader from './platform.frag?raw';

// Each raised platform uses the building's local basis. The top is level
// with the octagonal foundation. The skirt extends below the shoreline.
function deckGeometry( section ) {
    const vertices = [];
    const ring = ( inset, z ) => platformEdge( inset, section ).map( ( p ) => [ ...p, z ] );
    let edge = ring( 0.07, -0.85 );
    for ( const next of [ ring( 0, -0.22 ), ring( 0, -0.075 ), ring( 0.083, 0 ) ] ) {
        for ( let i = 0; i < edge.length; i++ ) {
            const j = ( i + 1 ) % edge.length;
            vertices.push( ...edge[ i ], ...edge[ j ], ...next[ i ] );
            vertices.push( ...next[ i ], ...edge[ j ], ...next[ j ] );
        }
        edge = next;
    }
    for ( let i = 0; i < edge.length; i++ )
        vertices.push( 0, 0, 0, ...edge[ i ], ...edge[ ( i + 1 ) % edge.length ] );
    const geometry = new BufferGeometry();
    geometry.setAttribute( 'position', new Float32BufferAttribute( vertices, 3 ) );
    return geometry;
}

function ground( layout, texture, daylight ) {
    const { width, height, landed } = layout;
    const { planet, unit } = landed;
    const [ sea, land, ice ] = planet.surface.map( ( value ) => new Color( value ) );
    const seed = seedFor( planet.id );
    const d = cameraDistance( width, height );
    const material = new ShaderMaterial( {
        vertexShader: vertex,
        fragmentShader: lattice + fragment,
        uniforms: {
            unit: { value: unit },
            scale: { value: d },
            seed: { value: terrainSeed( seed ) },
            geology: { value: terrainFor( seed ) },
            lattice: { value: texture },
            sea: { value: sea },
            land: { value: land },
            ice: { value: ice },
            daylight: { value: daylight },
        },
    } );
    const resolution = Math.min( 172, Math.max( 88, Math.ceil( d / 8 ) ) );
    const { vertices, relief } = groundGrid( layout, resolution );
    const geometry = new PlaneGeometry( 1, 1, resolution, resolution );
    geometry.setAttribute( 'position', new BufferAttribute( vertices, 3 ) );
    geometry.setAttribute( 'relief', new BufferAttribute( relief, 3 ) );
    geometry.computeVertexNormals();
    const terrain = new Mesh( geometry, material );
    // The vertex shader converts the lot dimensions to scene units.
    terrain.frustumCulled = false;
    return terrain;
}

export function landscape( layout, texture, daylight, markers ) {
    const district = settlement( layout.sites, layout.landed );
    for ( const section of [ 'theory', 'numerical' ] ) {
        const sites = layout.sites.filter( ( plot ) => plot.site.section === section );
        if ( !sites.length ) continue;
        const deck = groundLights( sites, daylight, {
            geometry: deckGeometry( section ),
            shader,
            section,
        } );
        markers.push( deck.mark );
        district.add( deck.mesh );
    }
    district.add( ground( layout, texture, daylight ) );
    return district;
}
