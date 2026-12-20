import {
    AdditiveBlending,
    BoxGeometry,
    CylinderGeometry,
    Float32BufferAttribute,
    Group,
    InstancedMesh,
    LatheGeometry,
    Matrix4,
    MeshBasicMaterial,
    MeshPhongMaterial,
    Object3D,
    PlaneGeometry,
    ShaderMaterial,
    Vector2,
    Vector3,
    Color,
} from 'three';
import { RoundedBoxGeometry } from 'three/addons/geometries/RoundedBoxGeometry.js';

// The feed and its three supports meet at the focus of a paraboloid.
const dishRadius = 0.69;
const focalLength = 0.625;
const dishHeight = 1.03;
const dishTilt = 0.58;
const depth = ( r ) => ( r * r ) / ( 4 * focalLength );
function bowl( radius, underside = false ) {
    return Array.from( { length: 9 }, ( _, i ) => {
        const r = ( i * radius ) / 8;
        return new Vector2( r, depth( r ) - ( underside ? 0.061 : 0 ) );
    } );
}

// Model the seams in the reflector without drawing overlapping surfaces.
// Keep the profile on the same parabola from the hub to the rim.
function reflector() {
    const radius = dishRadius - 0.052;
    const profile = bowl( radius );
    const seams = new Set( [ profile[ 4 ], profile[ 7 ] ] );
    for ( const { x } of seams ) {
        for ( const r of [ x - 0.012, x + 0.012 ] ) profile.push( new Vector2( r, depth( r ) ) );
    }
    profile.sort( ( a, b ) => b.x - a.x );
    const surface = new LatheGeometry( profile, 32 );
    const colors = [];
    for ( let i = 0; i <= 32; i++ ) {
        for ( const p of profile ) {
            const value = seams.has( p ) ? 0.46 : i % 4 === 0 ? 0.8 : 1;
            colors.push( value, value, value );
        }
    }
    surface.setAttribute( 'color', new Float32BufferAttribute( colors, 3 ) );
    return surface;
}

// The beacon shares its color with the result marker. Face the optical halo
// toward the viewer, but keep the source on the antenna and depth test it.
function beacons() {
    return new ShaderMaterial( {
        transparent: true,
        blending: AdditiveBlending,
        depthWrite: false,
        vertexShader: `
            varying vec2 offset;
            varying vec3 tint;
            void main() {
                mat4 v = modelViewMatrix * instanceMatrix;
                offset = position.xy * 2.;
                tint = instanceColor;
                vec4 center = v[3];
                center.xy += position.xy * length(v[0].xyz);
                gl_Position = projectionMatrix * center;
            }
        `,
        fragmentShader: `
            varying vec3 tint;
            varying vec2 offset;
            void main() {
                float radius = length(offset);
                float glow = .6 * exp(-5.8 * radius) * (1. - smoothstep(.5,1.,radius));
                gl_FragColor = vec4(tint, glow);
                #include <colorspace_fragment>
            }
        `,
    } );
}

// Use the local Y axis as the normal of each foundation. A single instanced mesh draws
// every copy of a part, including the small lights on the roofs.
export function settlement( sites, landed ) {
    const round = ( sides ) => new CylinderGeometry( 1, 1, 1, sides );
    const geometry = {
        block: () => new BoxGeometry(),
        casing: () => new RoundedBoxGeometry( 1, 1, 1, 1, 0.056 ),
        pad: () => round( 8 ),
        turret: () => new CylinderGeometry( 0.32, 0.56, 1, 8 ),
        drum: () => round( 16 ),
        beacon: () => new PlaneGeometry(),
        mirror: reflector,
        dish: () =>
            new LatheGeometry(
                [
                    new Vector2( dishRadius - 0.052, depth( dishRadius - 0.052 ) ),
                    new Vector2( dishRadius - 0.045, depth( dishRadius ) + 0.009 ),
                    new Vector2( dishRadius, depth( dishRadius ) ),
                    ...bowl( dishRadius, true ).reverse(),
                ].reverse(),
                32,
            ),
    };
    const metal = new MeshPhongMaterial( {
        color: 0xffffff,
        shininess: 52,
        flatShading: true,
    } );
    const lamp = new MeshBasicMaterial();
    const batches = new Map();
    const unit = new Object3D();
    const base = new Matrix4();
    const steel = '#879cb3',
        hull = '#223349',
        roof = '#d5e7ed',
        glass = '#101e38';
    function place( shape, color, emissive ) {
        const key = shape + ( emissive ? '-light' : '' );
        if ( !batches.has( key ) ) batches.set( key, { shape, emissive, parts: [] } );
        unit.updateMatrix();
        batches
            .get( key )
            .parts.push( { matrix: base.clone().multiply( unit.matrix ), color: new Color( color ) } );
    }
    function part( shape, color, x, y, z, w, h, d, emissive = false, turn = 0, tilt = 0 ) {
        unit.position.set( x, y, z );
        unit.scale.set( w, h, d );
        unit.rotation.set( tilt, turn, 0 );
        place( shape, color, emissive );
    }
    function strut( start, end ) {
        const axis = end.clone().sub( start );
        unit.position.lerpVectors( start, end, 0.5 );
        unit.scale.set( 0.018, axis.length(), 0.018 );
        unit.quaternion.setFromUnitVectors( new Vector3( 0, 1, 0 ), axis.normalize() );
        place( 'drum', hull, false );
    }
    function tower( color, paired ) {
        // A tower marks one record, even if the source groups several theorems.
        const height = 1.45;
        part( 'casing', steel, 0, 0.31, 0, 1.03, 0.28, 0.85 );
        part( 'casing', hull, 0, 0.34, 0.43, 0.5, 0.27, 0.17 );
        part( 'block', glass, 0, 0.33, 0.52, 0.23, 0.23, 0.02 );
        for ( const side of [ -1, 1 ] )
            part( 'block', color, 0.15 * side, 0.36, 0.52, 0.027, 0.13, 0.022, true );
        for ( let i = 0; i < 3; i++ )
            part( 'block', steel, 0, 0.29 - i * 0.029, 0.54 + i * 0.055, 0.33, 0.026, 0.058 );
        part( 'block', hull, 0, 0.43 + height / 2, 0, 0.62, height, 0.6 );
        for ( let floor = 0; floor < 4; floor++ ) {
            const y = 0.49 + ( floor * height ) / 4;
            part( 'block', color, 0, y, 0, 0.66, 0.065, 0.64, true );
            part( 'block', steel, 0, y + 0.075, 0, 0.69, 0.06, 0.68 );
            part( 'block', glass, 0, y + 0.2, 0, 0.616, 0.14, 0.614 );
            for ( const x of [ -0.21, -0.07, 0.07, 0.21 ] )
                part( 'block', roof, x, y + 0.21, 0.31, 0.079, 0.047, 0.018, true );
        }
        for ( const side of [ -1, 1 ] ) {
            part( 'casing', roof, 0.405 * side, 0.45 + height * 0.35, 0, 0.16, height * 0.84, 0.66 );
            part( 'block', hull, 0.49 * side, 1.02, -0.03, 0.026, 0.89, 0.4 );
            part( 'block', color, 0.51 * side, 1.15, -0.1, 0.022, 0.48, 0.052, true );
            part( 'block', steel, 0.51 * side, 1.05, 0.032, 0.028, 0.68, 0.058 );
            part( 'casing', hull, 0.57 * side, 0.53, 0.23, 0.17, 0.58, 0.64 );
            part( 'block', color, 0.57 * side, 0.84, 0.23, 0.16, 0.09, 0.59, true );
            part( 'block', steel, side * 0.57, 0.51, 0.55, 0.092, 0.43, 0.02 );
            part( 'block', glass, side * 0.405, 1.13, 0.33, 0.069, 0.66, 0.02 );
            part( 'block', color, side * 0.405, 1.17, 0.344, 0.023, 0.51, 0.016, true );
        }
        part( 'casing', roof, 0, height + 0.44, 0, 0.7, 0.13, 0.69 );
        part( 'block', hull, 0, height + 0.52, 0, 0.51, 0.08, 0.5 );
        part( 'block', color, 0, height + 0.57, 0, 0.42, 0.05, 0.41, true );
        for ( const side of paired ? [ -1, 1 ] : [ 1 ] ) {
            const x = side * 0.13;
            const z = -side * 0.12;
            part( 'drum', hull, x, height + 0.62, z, 0.11, 0.11, 0.11 );
            part( 'drum', steel, x, height + 0.73, z, 0.046, 0.44, 0.046 );
            part( 'drum', color, x, height + 0.96, z, 0.065, 0.1, 0.065, true );
            part( 'beacon', color, x, height + 1, z, 0.95, 0.95, 1 );
        }
    }
    function archive( color ) {
        part( 'block', hull, -0.1, 0.82, 0, 1, 0.45, 0.89 );
        for ( const y of [ 0.71, 0.93 ] ) {
            part( 'block', color, -0.1, y, 0, 1.02, 0.06, 0.91, true );
            part( 'block', steel, -0.1, y + 0.07, 0, 1.05, 0.06, 0.93 );
            for ( const x of [ -0.32, -0.1, 0.12 ] )
                part( 'block', glass, x, y, 0.46, 0.052, 0.082, 0.029 );
        }
        for ( const side of [ -1, 1 ] ) {
            part( 'casing', roof, -0.1 + 0.45 * side, 0.88, 0, 0.12, 0.69, 0.97 );
            part( 'block', steel, -0.1 + 0.31 * side, 1.19, 0, 0.15, 0.13, 0.73 );
        }
        part( 'block', glass, -0.1, 1.15, 0, 0.56, 0.22, 0.78 );
        part( 'block', color, -0.1, 1.28, 0, 0.36, 0.06, 0.67, true );
        part( 'drum', steel, 0.53, 0.86, -0.12, 0.155, 0.52, 0.155 );
        for ( const y of [ 0.71, 0.93, 1.07 ] ) part( 'drum', hull, 0.53, y, -0.12, 0.168, 0.046, 0.168 );
        part( 'drum', color, 0.53, 1.13, -0.12, 0.113, 0.09, 0.113, true );
        part( 'beacon', color, 0.53, 1.17, -0.12, 0.76, 0.76, 1 );
    }
    function rotunda( color ) {
        part( 'pad', glass, 0, 0.82, 0, 0.528, 0.4, 0.528 );
        for ( const y of [ 0.73, 0.92 ] ) part( 'pad', color, 0, y, 0, 0.535, 0.093, 0.535, true );
        for ( let i = 0; i < 8; i++ ) {
            const angle = ( i * Math.PI ) / 4;
            const x = 0.53 * Math.sin( angle );
            const z = 0.53 * Math.cos( angle );
            part( 'block', roof, x, 0.816, z, 0.082, 0.394, 0.1, false, angle );
        }
        part( 'pad', hull, 0, 1.014, 0, 0.617, 0.077, 0.617 );
        part( 'turret', roof, 0, 1.121, 0, 1.06, 0.153, 1.06 );
        part( 'pad', glass, 0, 1.218, 0, 0.344, 0.095, 0.344 );
        part( 'pad', color, 0, 1.27, 0, 0.275, 0.072, 0.275, true );
        part( 'pad', hull, 0, 1.291, 0, 0.15, 0.052, 0.15 );
        part( 'beacon', color, 0, 1.31, 0, 0.99, 0.99, 1 );
    }
    function wings( color ) {
        // Two long bays share a passage and an entrance.
        part( 'block', glass, 0, 0.82, 0, 0.44, 0.406, 0.57 );
        part( 'block', color, 0, 0.84, 0, 0.44, 0.092, 0.59, true );
        part( 'block', roof, 0, 1.028, 0, 0.44, 0.079, 0.65 );
        for ( const side of [ -1, 1 ] ) {
            const x = side * 0.383;
            part( 'casing', hull, x, 0.856, 0, 0.44, 0.51, 0.953 );
            for ( const y of [ 0.723, 0.951 ] ) {
                part( 'block', color, x, y, 0, 0.462, 0.094, 0.97, true );
                part( 'block', steel, x, y + 0.068, 0, 0.486, 0.048, 1 );
            }
            for ( const z of [ -0.295, 0, 0.295 ] )
                part( 'block', glass, x + side * 0.231, 0.85, z, 0.038, 0.427, 0.06 );
            part( 'casing', roof, x, 1.115, 0, 0.52, 0.155, 1.06 );
            part( 'block', glass, x, 1.214, 0, 0.34, 0.082, 0.946 );
            part( 'block', color, x, 1.25, 0, 0.197, 0.053, 0.835, true );
            part( 'beacon', color, x, 1.28, -0.37, 0.55, 0.55, 1 );
        }
    }
    function terrace( color ) {
        // Three stepped floors make a lemma visible even from above.
        for ( let i = 0; i < 3; i++ ) {
            const y = 0.711 + 0.213 * i;
            const w = 1.284 - 0.275 * i;
            const d = 0.901 - 0.194 * i;
            part( 'block', glass, 0, y, 0, w, 0.193, d );
            part( 'block', color, 0, y, 0, w + 0.02, 0.083, d + 0.02, true );
            part( 'casing', i === 1 ? steel : roof, 0, y + 0.092, 0, w + 0.064, 0.079, d + 0.081 );
            for ( const side of [ -1, 1 ] )
                part( 'block', hull, side * w * 0.29, y, 0, 0.07, 0.129, d + 0.038 );
        }
        part( 'block', hull, 0, 1.277, 0, 0.645, 0.056, 0.461 );
        for ( const x of [ -0.192, 0, 0.192 ] )
            part( 'block', color, x, 1.3, 0, 0.114, 0.033, 0.353, true );
        part( 'beacon', color, 0, 1.32, 0, 0.85, 0.85, 1 );
    }
    function hall( color, design ) {
        part( 'casing', glass, 0, 0.39, 0, 1.32, 0.38, 1.07 );
        part( 'block', color, 0, 0.43, 0, 1.37, 0.08, 1.1, true );
        part( 'casing', steel, 0, 0.57, 0, 1.44, 0.11, 1.14 );
        if ( design === 'rotunda' ) rotunda( color );
        else if ( design === 'wings' ) wings( color );
        else if ( design === 'terrace' ) terrace( color );
        else archive( color );
        part( 'block', glass, 0, 0.33, 0.7, 0.59, 0.21, 0.33 );
        part( 'block', steel, 0, 0.316, 0.87, 0.19, 0.166, 0.017 );
        for ( const side of [ -1, 1 ] )
            part( 'block', color, side * 0.18, 0.345, 0.87, 0.065, 0.07, 0.019, true );
        part( 'block', roof, 0, 0.47, 0.69, 0.62, 0.065, 0.36 );
    }
    // All five instrument layouts fit the same low volume under the
    // reflector. The central receiver stays above its original pivot.
    function equipment( design, color, sign ) {
        const side = design === 'figureTable' ? ( sign < 0 ? 'figure' : 'table' ) : design;
        const x = sign * 0.8;
        part( 'block', steel, sign * 0.63, 0.4, 0, 0.44, 0.08, 0.07 );
        if ( side === 'figure' ) {
            // An optical sensor on a circular gimbal.
            const u = sign * 0.85;
            part( 'drum', hull, u, 0.335, 0, 0.308, 0.22, 0.308 );
            part( 'drum', steel, u, 0.45, 0, 0.292, 0.066, 0.292 );
            part( 'drum', color, u, 0.483, 0, 0.24, 0.038, 0.24, true );
            part( 'drum', glass, u, 0.51, 0, 0.17, 0.045, 0.17 );
            part( 'drum', color, u + 0.059, 0.538, -0.042, 0.04, 0.009, 0.04, true );
        } else if ( side === 'table' ) {
            part( 'casing', steel, x, 0.346, 0, 0.44, 0.23, 1.05 );
            part( 'block', glass, x, 0.47, 0, 0.435, 0.068, 1 );
            for ( const dx of [ -0.096, 0.096 ] )
                for ( let i = 0; i < 4; i++ )
                    part(
                        'block',
                        color,
                        x + dx,
                        0.514,
                        ( i - 1.5 ) * 0.24,
                        0.144,
                        0.025,
                        0.185,
                        true,
                    );
        } else if ( side === 'example' ) {
            part( 'casing', hull, x, 0.31, 0, 0.38, 0.17, 0.85 );
            for ( const z of [ -0.289, 0.289 ] ) {
                part( 'pad', steel, x, 0.38, z, 0.245, 0.17, 0.245 );
                part( 'pad', glass, x, 0.474, z, 0.215, 0.037, 0.215 );
                part( 'pad', color, x, 0.508, z, 0.153, 0.054, 0.153, true );
            }
        } else if ( side === 'algorithm' ) {
            part( 'casing', glass, x, 0.35, 0, 0.452, 0.23, 1.01 );
            for ( const z of [ -1, 1 ] ) {
                for ( let i = -1; i <= 1; i++ )
                    part(
                        'block',
                        color,
                        x + i * 0.137,
                        0.47,
                        z * ( 0.33 - 0.03 * i ),
                        0.044,
                        0.028,
                        0.26 - i * 0.06,
                        true,
                    );
            }
            part( 'casing', roof, x, 0.49, 0, 0.39, 0.086, 0.407 );
            part( 'block', hull, x, 0.532, 0, 0.24, 0.018, 0.24 );
        } else {
            part( 'block', glass, x, 0.42, 0, 0.42, 0.067, 1.15 );
            for ( let i = -2; i <= 2; i++ )
                part( 'block', color, x, 0.46, i * 0.22, 0.37, 0.02, 0.155, true );
            part( 'block', glass, x, 0.47, 0, 0.028, 0.023, 1.1 );
        }
    }
    function observatory( color, design ) {
        part( 'drum', steel, 0, 0.41, 0, 0.44, 0.47, 0.44 );
        part( 'drum', color, 0, 0.53, 0, 0.455, 0.11, 0.455, true );
        part( 'drum', hull, 0, 0.72, -0.04, 0.13, 0.33, 0.13 );
        part( 'dish', roof, 0, dishHeight, 0, 1, 1, 1, false, 0, dishTilt );
        part( 'mirror', color, 0, dishHeight, 0, 1, 1, 1, false, 0, dishTilt );
        const axis = new Vector3( 1, 0, 0 );
        function local( x, y, z ) {
            const point = new Vector3( x, y, z ).applyAxisAngle( axis, dishTilt );
            point.y += dishHeight;
            return point;
        }
        const pivot = local( 0, -0.125, 0 );
        part( 'drum', steel, ...pivot, 0.159, 0.132, 0.159, false, 0, dishTilt );
        const feed = local( 0, focalLength, 0 );
        for ( let i = 0; i < 3; i++ ) {
            const angle = ( i * 2 * Math.PI ) / 3 - Math.PI / 2;
            const r = dishRadius - 0.035;
            strut( local( r * Math.cos( angle ), depth( r ), r * Math.sin( angle ) ), feed );
        }
        const pole = local( 0, focalLength / 2, 0 );
        const cap = local( 0, focalLength + 0.092, 0 );
        part( 'drum', steel, ...pole, 0.029, focalLength, 0.029, false, 0, dishTilt );
        part( 'drum', hull, ...feed, 0.09, 0.16, 0.09, false, 0, dishTilt );
        part( 'drum', color, ...cap, 0.062, 0.046, 0.062, true, 0, dishTilt );
        part( 'beacon', color, ...cap, 0.73, 0.73, 1 );
        for ( const sign of [ -1, 1 ] ) equipment( design, color, sign );
    }
    for ( const { normal, position, size, site } of sites ) {
        const up = new Vector3( ...normal );
        const east = new Vector3( up.z, 0, -up.x ).normalize();
        if ( !east.lengthSq() ) east.set( 1, 0, 0 );
        const south = new Vector3().crossVectors( east, up );
        base.makeBasis( east, up, south )
            .setPosition( ...position )
            .scale( new Vector3( size, size, size ) );
        base.multiply( new Matrix4().makeRotationY( -0.45 ) );
        const { color } = site.signal;
        part( 'pad', hull, 0, 0.0, 0, 1, 0.17, 1 );
        part( 'pad', color, 0, 0.092, 0, 0.971, 0.073, 0.971, true );
        part( 'pad', steel, 0, 0.149, 0, 0.91, 0.069, 0.91 );
        part( 'pad', hull, 0, 0.192, 0, 0.8, 0.068, 0.8 );
        if ( site.section === 'numerical' ) observatory( color, site.building.design );
        else if ( site.building.shape === 'tower' ) tower( color, site.building.design === 'paired' );
        else hall( color, site.building.design );
    }
    // Reuse the building batches. Everything on the walkway stays below
    // deck level so it cannot hide a building or change a picking target.
    if ( landed ) {
        const scale = landed.unit;
        for ( const { x, z, across, width, length } of landed.walkways ) {
            base.makeScale( scale, scale, scale ).setPosition( x * scale, 0, z * scale );
            if ( across ) base.multiply( new Matrix4().makeRotationY( Math.PI / 2 ) );
            part( 'block', '#172839', 0, -0.054, 0, width, 0.054, length );
            part( 'block', '#465e76', 0, -0.025, 0, width * 0.76, 0.019, length );
            for ( const side of [ -1, 1 ] ) {
                const offset = 0.426 * width * side;
                part( 'block', hull, offset, -0.022, 0, 0.024, 0.03, length );
                part( 'block', steel, offset, -0.007, 0, 0.012, 0.005, length );
                part( 'block', '#bad7e3', offset, -0.005, 0, 0.024, 0.005, 0.028 );
            }
            for ( let i = 0; i < length / 2 - 0.03; i += 0.082 ) {
                part( 'block', hull, 0, -0.015, i, 0.116, 0.005, 0.009 );
                if ( i ) part( 'block', hull, 0, -0.015, -i, 0.116, 0.005, 0.009 );
            }
        }
    }
    const group = new Group();
    const shapes = {};
    for ( const { shape, emissive, parts } of batches.values() ) {
        let shader = emissive ? lamp : metal;
        if ( shape === 'beacon' ) shader = beacons();
        if ( shape === 'mirror' ) {
            shader = metal.clone();
            shader.vertexColors = true;
        }
        const model = ( shapes[ shape ] ??= geometry[ shape ]() );
        const mesh = new InstancedMesh( model, shader, parts.length );
        if ( shape === 'beacon' ) mesh.renderOrder = 1;
        parts.forEach( ( { matrix, color }, i ) => {
            mesh.setMatrixAt( i, matrix );
            mesh.setColorAt( i, color );
        } );
        group.add( mesh );
    }
    return group;
}
