import {
    AdditiveBlending,
    BufferGeometry,
    Color,
    DataTexture,
    DirectionalLight,
    DoubleSide,
    Euler,
    Float32BufferAttribute,
    Group,
    HemisphereLight,
    InstancedBufferAttribute,
    InstancedMesh,
    LinearFilter,
    LineBasicMaterial,
    LineSegments,
    Matrix4,
    Object3D,
    PerspectiveCamera,
    PlaneGeometry,
    RepeatWrapping,
    RingGeometry,
    Scene,
    ShaderMaterial,
    SphereGeometry,
    Vector3,
    WebGLRenderer,
} from 'three';
import { cameraDistance, orbitPoint } from './layout.js';
import { settlement } from './buildings.js';
import { groundLights } from './ground.js';
import { landscape } from './landscape.js';
import { atmospherePass } from './atmospherePass.js';
import { starfield } from './starfield.js';
import {
    ringOrientation,
    ringVisibility,
    terrainFor,
    terrainLattice,
    terrainSeed,
} from './worlds.js';
import vertexShader from './world.vert?raw';
import lattice from './lattice.glsl?raw';
import sunFragment from './sun.frag?raw';
import planetFragment from './planet.frag?raw';

const translucent = { transparent: true, depthWrite: false };

function material( kind, fragmentShader, settings = {} ) {
    return new ShaderMaterial( {
        defines: { [ kind ]: 1 },
        vertexShader,
        fragmentShader,
        ...settings,
    } );
}

function atmosphere() {
    return material(
        'HALO',
        `
        varying vec3 bodyCenter;
        varying vec3 eye;
        varying vec3 tint;
        #ifdef VOYAGE
            varying float focus;
        #endif
        void main() {
            vec3 miss = cross(normalize(eye), bodyCenter);
            float turn = sqrt(max(0., 1. - dot(miss, miss)));
            float glow = smoothstep(.03,.415,turn);
            gl_FragColor = vec4(tint, glow * glow * .46);
            #ifdef VOYAGE
                gl_FragColor.a *= mix(.32,1.,focus);
            #endif
            #include <colorspace_fragment>
        }
    `,
        { ...translucent, blending: AdditiveBlending },
    );
}

function rings( opacity, orbitLit ) {
    return material(
        'RINGS',
        `
        uniform float visibility;
        varying vec3 local;
        varying vec3 tint;
        varying vec3 offset;
        varying vec3 light;
        #ifdef VOYAGE
            varying float focus;
        #endif
        void main() {
            float radius = length(local.xy);
            float pixel = fwidth(radius);
            float stripe = .28 + .16 * sin(57. * radius) * (1. - smoothstep(.02,.1,pixel));
            stripe += .08 * sin(294. * radius) * (1. - smoothstep(.004,.03,pixel));
            stripe *= .2 + .8 * smoothstep(.008, .023, abs(radius - 1.455) + .1 * pixel);
            stripe *= 1. - .48 * smoothstep(1.56,1.59,radius);
            // Project the planet's shadow along the rays from the system star.
            vec3 sun = normalize(light);
            float t = dot(offset, sun);
            float distance = length(offset - sun * t);
            float lit = max(smoothstep(.92,1.04,distance), smoothstep(-.15,.15,t));
            vec3 dust = mix(tint,vec3(1.,.9,.77),.67);
            dust *= .19 + .81 * lit;
            gl_FragColor = vec4(dust, stripe * visibility);
            #ifdef VOYAGE
                gl_FragColor.a *= mix(.45,1.,focus);
            #endif
            #include <colorspace_fragment>
        }
    `,
        {
            ...translucent,
            side: DoubleSide,
            forceSinglePass: true,
            uniforms: { visibility: opacity, orbitLit: { value: orbitLit } },
        },
    );
}

function latticeTexture() {
    const values = new Uint8Array( 256 * 256 * 4 );
    const field = terrainLattice();
    for ( let y = 0; y < 256; y++ ) {
        for ( let x = 0; x < 256; x++ ) {
            const k = ( ( y + 17 ) % 256 ) * 256 + ( ( x + 37 ) % 256 );
            const i = x + y * 256;
            values[ i * 4 ] = field[ i ];
            values[ i * 4 + 1 ] = field[ k ];
            values[ i * 4 + 3 ] = 255;
        }
    }
    const texture = new DataTexture( values, 256, 256 );
    texture.wrapS = texture.wrapT = RepeatWrapping;
    texture.minFilter = texture.magFilter = LinearFilter;
    texture.needsUpdate = true;
    return texture;
}
// A full atlas needs the same number of draw calls as one system.
function instances( bodies, geometry, shader, scale = 1 ) {
    const mesh = new InstancedMesh( geometry, shader, bodies.length );
    const transform = new Object3D();
    bodies.forEach( ( body, index ) => {
        transform.position.set( ...body.position );
        transform.scale.setScalar( body.radius * scale );
        if ( shader.defines.RINGS ) transform.rotation.copy( body.tilt );
        transform.updateMatrix();
        mesh.setMatrixAt( index, transform.matrix );
        if ( !shader.defines.PLANET ) mesh.setColorAt( index, new Color( body.tint || body.color ) );
    } );
    // The vertex shader expands both planes beyond the underlying geometry.
    if ( shader.defines.FLARE || shader.defines.HALO ) mesh.frustumCulled = false;
    return mesh;
}

// Moving between the three maps only changes the placement of each body.
// Keep its texture, lighting and ring orientation on the same GPU instance.
function moveInstances( mesh, bodies ) {
    const attribute = mesh.instanceMatrix;
    const base = attribute.array.slice();
    mesh.frustumCulled = false;
    return ( _, { placements, orbitGain } ) => {
        mesh.visible = !bodies[ 0 ].system || orbitGain > 0;
        if ( !mesh.visible ) return;
        const target = attribute.array;
        for ( let i = 0; i < bodies.length; i++ ) {
            const offset = 16 * i;
            const body = bodies[ i ];
            const next = placements.get( body.key );
            const factor = next.radius / body.radius;
            for ( let j = offset; j < offset + 12; j++ ) target[ j ] = base[ j ] * factor;
            target.set( next.position, offset + 12 );
        }
        attribute.needsUpdate = true;
    };
}

function orbitLines( layout ) {
    const geometry = new BufferGeometry();
    const position = [],
        colors = [],
        indices = [];
    const count = layout.level === 'system' ? 192 : 96;
    for ( const orbit of layout.orbits ) {
        const tint = new Color( orbit.color );
        const offset = position.length / 3;
        for ( let i = 0; i < count; i++ ) {
            position.push( ...orbitPoint( orbit, ( i * Math.PI * 2 ) / count ) );
            colors.push( tint.r, tint.g, tint.b );
            indices.push( offset + i, offset + ( ( i + 1 ) % count ) );
        }
    }
    geometry.setAttribute( 'position', new Float32BufferAttribute( position, 3 ) );
    geometry.setAttribute( 'color', new Float32BufferAttribute( colors, 3 ) );
    geometry.setIndex( indices );
    const opacity = layout.level === 'system' ? 0.29 : 0.208;
    return new LineSegments(
        geometry,
        new LineBasicMaterial( { ...translucent, vertexColors: true, opacity } ),
    );
}

const daylight = new Vector3( -0.74, 0.61, 0.57 ).normalize();

function content( layout, texture, ringOpacity, markers ) {
    if ( layout.landed ) return landscape( layout, texture, daylight, markers );
    const root = new Group();
    function add( bodies, ...parts ) {
        const mesh = instances( bodies, ...parts );
        if ( layout.formation ) markers.push( moveInstances( mesh, bodies ) );
        root.add( mesh );
    }
    const surface = layout.level === 'surface';
    // The silhouette of an overview planet is usually less than 20 px wide.
    // Keep one geometry per scene and reserve the fine mesh for close views.
    const [ meridians, parallels ] = {
        galaxy: [ 20, 14 ],
        fly: [ 48, 32 ],
        system: [ 32, 20 ],
        neighbors: [ 28, 20 ],
        topic: [ 44, 28 ],
        bridge: [ 36, 24 ],
        citations: [ 64, 42 ],
        linked: [ 80, 56 ],
        'result-path': [ 80, 56 ],
        path: [ 44, 28 ],
        link: [ 80, 56 ],
        surface: [ 88, 60 ],
    }[ layout.level ];
    const sphere = new SphereGeometry( 1, meridians, parallels );
    const suns = [],
        worlds = [],
        ringed = [];
    const data = {
        seaColor: [],
        landColor: [],
        iceColor: [],
        sunlight: [],
        parameters: [],
        ringAxis: [],
    };
    let sun;
    for ( const body of layout.bodies ) {
        if ( body.inactive ) continue;
        if ( body.system ) {
            sun = body;
            suns.push( body );
            continue;
        }
        const { seed } = body;
        const [ sea, land, ice ] = body.planet.surface.map( ( value ) => new Color( value ) );
        const light = daylight.clone();
        if ( sun ) {
            light
                .fromArray( sun.position )
                .sub( new Vector3( ...body.position ) )
                .normalize();
            light.z = 0.36 + light.z * 0.44;
        }
        data.seaColor.push( ...sea );
        data.landColor.push( ...land );
        data.iceColor.push( ...ice );
        data.sunlight.push( ...light );
        data.parameters.push( terrainSeed( seed ), terrainFor( seed ) );
        worlds.push( { ...body, tint: ice.clone().lerp( new Color( body.color ), 0.38 ) } );
        if ( body.ring ) {
            // Use one orientation for the annulus and its shadow on the planet.
            const axis = ringOrientation( seed, layout );
            const tilt = new Euler( axis.tilt, 0, axis.roll, 'ZXY' );
            ringed.push( { ...body, light, tilt } );
            data.ringAxis.push( ...new Vector3( 0, 0, 1 ).applyEuler( tilt ) );
        } else data.ringAxis.push( 0, 0, 0 );
    }
    if ( suns.length ) {
        const uniforms = { lattice: { value: texture } };
        const star = material( 'STAR', lattice + sunFragment, { uniforms } );
        const flare = material( 'FLARE', lattice + sunFragment, {
            ...translucent,
            uniforms: { ...uniforms, showStreak: { value: !layout.bridge } },
            blending: AdditiveBlending,
        } );
        // The central star fills the screen at maximum zoom. Keep the
        // planet mesh small while smoothing the silhouette of this disk.
        const disk = layout.level === 'system' ? new SphereGeometry( 1, 52, 34 ) : sphere;
        add( suns, disk, star );
        add( suns, new PlaneGeometry( 2, 2 ), flare );
    }
    if ( worlds.length ) {
        for ( const [ key, values ] of Object.entries( data ) ) {
            const size = key === 'parameters' ? 2 : 3;
            sphere.setAttribute( key, new InstancedBufferAttribute( new Float32Array( values ), size ) );
        }
        const uniforms = {
            lattice: { value: texture },
            closeUp: { value: surface },
            orbitLit: { value: !!sun },
            ringVisibility: ringOpacity,
        };
        add( worlds, sphere, material( 'PLANET', lattice + planetFragment, { uniforms } ) );
        add( worlds, new PlaneGeometry( 2, 2 ), atmosphere(), 1.076 );
        if ( ringed.length ) {
            const belt = new RingGeometry( 1.205, 1.66, Math.min( 160, meridians * 3 ) );
            const light = new Float32Array( ringed.flatMap( ( body ) => body.light.toArray() ) );
            belt.setAttribute( 'sunlight', new InstancedBufferAttribute( light, 3 ) );
            add( ringed, belt, rings( ringOpacity, !!sun ) );
        }
    }
    function build( sites, center ) {
        if ( !sites.length ) return;
        const source = settlement( sites );
        const ground = groundLights( sites, daylight );
        source.add( ground.mesh );
        markers.push( ground.mark );
        if ( center ) source.position.fromArray( center );
        root.add( source );
    }
    if ( surface ) build( layout.sites );
    if ( layout.level === 'neighbors' && layout.sites.length )
        build( layout.sites, layout.bodies[ 0 ].position );
    if ( [ 'link', 'linked', 'result-path' ].includes( layout.level ) ) {
        for ( const body of layout.bodies ) {
            const sites = layout.sites.filter( ( site ) => site.planet === body.planet );
            build( sites, body.position );
        }
    }
    if ( layout.orbits.length ) {
        const lines = orbitLines( layout );
        root.add( lines );
        if ( layout.formation ) {
            const opacity = lines.material.opacity;
            markers.push( ( _, { orbitGain } ) => {
                lines.visible = orbitGain > 0;
                lines.material.opacity = opacity * orbitGain;
            } );
        }
    }
    if ( layout.level === 'fly' ) {
        const origin = { value: new Vector3() },
            destination = { value: new Vector3() };
        for ( const mesh of root.children ) {
            mesh.material.defines.VOYAGE = 1;
            Object.assign( mesh.material.uniforms, { origin, destination } );
        }
        markers.push( ( _, pose ) => {
            origin.value.fromArray( pose.origin );
            destination.value.fromArray( pose.destination );
        } );
    }
    return root;
}

function disposeContent( group ) {
    const resources = new Set();
    group.traverse( ( object ) => {
        if ( object.isInstancedMesh ) object.dispose();
        if ( object.geometry ) resources.add( object.geometry );
        if ( object.material ) resources.add( object.material );
    } );
    for ( const resource of resources ) resource.dispose();
}

export function createRenderer( canvas, context ) {
    const renderer = new WebGLRenderer( { canvas, context, antialias: true, alpha: true } );
    // A device can expose WebGL 2 and still reject a shader. Let the scene
    // switch to its projected map in that case.
    renderer.debug.onShaderError = () => {
        throw new Error( 'The star map shader could not compile.' );
    };
    const texture = latticeTexture();
    const ringOpacity = { value: 1 };
    const camera = new PerspectiveCamera();
    const axes = new Matrix4();
    const scene = new Scene();
    const field = starfield();
    scene.add( field.points );
    const key = new DirectionalLight( 0xfff4df, 2.7 );
    key.position.copy( daylight );
    const fill = new DirectionalLight( 0x80d6ff, 2 );
    fill.position.set( 3, 1, -3 );
    scene.add( key, fill, new HemisphereLight( 0xd6ecff, 0x7385ac, 1.67 ) );
    let layout, group, travel, departure, atmosphere;
    const markers = [];

    function completeJourney() {
        if ( !departure ) return;
        scene.remove( departure.group );
        disposeContent( departure.group );
        departure = null;
        atmosphere?.release();
    }

    function returnView( next ) {
        // An immediate return to orbit uses the same geometry. Keep only
        // the other altitude of this paper, at this size and result set.
        const view = departure?.layout;
        return (
            view &&
            view.width === next.width &&
            view.height === next.height &&
            !!view.landed === !!next.landed &&
            view.sites.length === next.sites.length &&
            view.sites.every( ( p, i ) => p.site === next.sites[ i ].site )
        );
    }

    function paint( world, pose, selected, screen ) {
        const { group, layout, markers } = world;
        const { width, height } = layout;
        const flying = layout.level === 'fly';
        field.points.visible = !layout.landed && !flying && !!screen;
        if ( field.points.visible ) field.follow( pose );
        for ( const mark of markers ) mark( selected, pose );
        ringOpacity.value = ringVisibility( layout, pose );
        camera.zoom = pose.zoom;
        camera.setViewOffset( width, height, -pose.x * width, -pose.y * height, width, height );
        if ( pose.eye ) {
            const { right: a, up: b, back: c } = pose;
            axes.set( a[ 0 ], b[ 0 ], c[ 0 ], 0, a[ 1 ], b[ 1 ], c[ 1 ], 0, a[ 2 ], b[ 2 ], c[ 2 ], 0, 0, 0, 0, 1 );
            camera.position.fromArray( pose.eye );
            camera.quaternion.setFromRotationMatrix( axes );
            travel.frame( screen, width, height, renderer.getPixelRatio() );
        } else group.rotation.set( pose.pitch, pose.yaw, 0, 'XYZ' );
        if ( pose.shift ) group.position.fromArray( pose.shift );
        else group.position.set( 0, 0, 0 );
        renderer.render( scene, camera );
    }

    function cross( arrival, journey, selected, screen ) {
        const [ globe, district ] = arrival.layout.landed
            ? [ departure, arrival ]
            : [ arrival, departure ];
        const orbit = () => {
            globe.group.visible = true;
            district.group.visible = false;
            paint( globe, journey.orbit, selected, screen );
        };
        const ground = () => {
            globe.group.visible = false;
            district.group.visible = true;
            paint( district, journey.street, selected, screen );
        };
        if ( !journey.street ) return orbit();
        if ( !journey.orbit ) return ground();
        atmosphere.render( journey, ground, orbit );
    }

    function draw( next, pose, selected, screen ) {
        const { width, height } = next;
        const ratio = Math.min(
            window.devicePixelRatio || 1,
            2,
            Math.sqrt( ( pose.journey?.compact ? 184000 : 4600000 ) / ( width * height ) ),
        );
        if (
            width !== layout?.width ||
            height !== layout?.height ||
            ratio !== renderer.getPixelRatio()
        ) {
            field.frame( screen, width, height, ratio );
            renderer.setDrawingBufferSize( width, height, ratio );
        }
        const journey = pose.journey;
        let previous, warm;
        if ( next !== layout ) {
            const crossing = group && journey?.source === layout;
            const reuse = crossing && returnView( next ) && departure;
            if ( reuse ) departure = null;
            else completeJourney();
            if ( crossing ) {
                departure = { group, layout, markers: [ ...markers ] };
            } else if ( group ) {
                previous = group;
                scene.remove( previous );
            }
            layout = next;
            const flying = layout.level === 'fly';
            if ( flying && !travel ) {
                travel = starfield( true );
                scene.add( travel.points );
            }
            if ( travel ) travel.points.visible = flying;
            markers.length = 0;
            if ( reuse ) {
                group = reuse.group;
                markers.push( ...reuse.markers );
            } else {
                group = content( layout, texture, ringOpacity, markers );
                scene.add( group );
            }
            if ( departure && !reuse ) {
                atmosphere ||= atmospherePass( renderer, camera, texture );
                warm = true;
            }
            const distance = cameraDistance( width, height );
            camera.position.set( 0, 0, distance );
            camera.quaternion.identity();
            camera.near = flying ? 0.24 : distance * 0.01;
            camera.far = flying ? 12000 : distance * 4;
            camera.fov = ( Math.atan( ( 0.5 * height ) / distance ) * 360 ) / Math.PI;
        }
        try {
            const arrival = { group, layout, markers };
            if ( warm ) {
                // Upload geometry and link the incoming shaders before
                // starting the clock. Rasterize only a corner of the buffer.
                departure.group.visible = false;
                renderer.setScissor( 0, 0, 2, 2 );
                renderer.setScissorTest( true );
                try {
                    paint( arrival, journey.goal, selected, screen );
                } finally {
                    renderer.setScissorTest( false );
                }
            }
            if ( journey && departure ) cross( arrival, journey, selected, screen );
            else {
                if ( departure ) {
                    departure.group.visible = false;
                    atmosphere.release();
                }
                group.visible = true;
                paint( arrival, pose, selected, screen );
            }
        } finally {
            // Keep shared GPU programs alive across a resize or a flight.
            if ( previous ) disposeContent( previous );
        }
    }
    function clearLayout() {
        completeJourney();
        if ( group ) {
            scene.remove( group );
            disposeContent( group );
        }
        group = layout = null;
        markers.length = 0;
        renderer.renderLists.dispose();
        renderer.setDrawingBufferSize( 1, 1, 1 );
    }
    function dispose() {
        completeJourney();
        atmosphere?.dispose();
        if ( group ) disposeContent( group );
        disposeContent( field.points );
        if ( travel ) disposeContent( travel.points );
        texture.dispose();
        renderer.dispose();
        if ( !context.isContextLost() ) renderer.forceContextLoss();
    }
    return { draw, clearLayout, dispose };
}
