import {
    BufferGeometry,
    Float32BufferAttribute,
    Points,
    ShaderMaterial,
    Vector3,
    Vector4,
} from 'three';

// Small points behind the map have no labels or research meaning. Give
// each one a fixed depth so nearby stars move farther during a flight.
export function starfield( flight = false ) {
    const geometry = new BufferGeometry();
    const limit = flight ? 11800 : 2150;
    const positions = [];
    const spectra = [];
    let seed = 82195;
    function random() {
        seed = Math.imul( seed, 1664525 ) + 1013904223;
        return ( seed >>> 0 ) / 4294967296;
    }
    for ( let i = 0; i < limit; i++ ) {
        if ( flight ) {
            // A spherical sky surrounds the entire orrery. Closer points
            // pass faster than distant ones when the camera changes position.
            const radius = random() < 0.22 ? 980 * random() ** ( 1 / 3 ) : 1320 + 3800 * random();
            const z = 2 * random() - 1;
            const angle = random() * Math.PI * 2;
            const r = radius * Math.sqrt( 1 - z * z );
            positions.push( r * Math.cos( angle ), r * Math.sin( angle ), z * radius );
        } else {
            const depth = 0.9 + 3 * random();
            positions.push( ( random() - 0.5 ) * 1.36 * depth, ( random() - 0.5 ) * 1.36 * depth, depth );
        }
        spectra.push( random(), random() ** 6 );
    }
    geometry.setAttribute( 'position', new Float32BufferAttribute( positions, 3 ) );
    geometry.setAttribute( 'spectrum', new Float32BufferAttribute( spectra, 2 ) );
    const offset = new Vector3();
    const crop = new Vector4();
    const scale = { value: 1 };
    const material = new ShaderMaterial( {
        defines: flight ? { FLIGHT: 1 } : {},
        depthWrite: false,
        transparent: true,
        uniforms: { offset: { value: offset }, crop: { value: crop }, scale },
        vertexShader: `
            attribute vec2 spectrum;
            uniform vec3 offset;
            uniform vec4 crop;
            uniform float scale;
            varying vec2 light;
            void main() {
                #ifdef FLIGHT
                vec4 ray = modelViewMatrix * vec4(position, 1.);
                gl_Position = projectionMatrix * ray;
                gl_Position.z = gl_Position.w * .999998;
                float depth = 1.1 - .35 * smoothstep(330., 3500., -ray.z);
                gl_PointSize = (7. + spectrum.y * 18.) * scale * depth * smoothstep(5., 75., -ray.z);
                light = spectrum;
                #else
                vec3 ray = position + offset;
                vec2 screen = ray.xy / ray.z;
                gl_Position = vec4(screen * crop.xy + crop.zw, .9999, 1.);
                light = spectrum;
                gl_PointSize = (6. + spectrum.y * 17.) * scale * position.z / ray.z;
                #endif
            }
        `,
        fragmentShader: `
            varying vec2 light;
            void main() {
                vec2 p = abs(gl_PointCoord - .5);
                float d2 = dot(p,p);
                float glow = exp(-20.*d2);
                float core = exp(-175.*d2);
                float rays = exp(-180.*min(p.x,p.y) - 6.*max(p.x,p.y));
                float alpha = (.48 + light.y*.47) * (core + glow*.24 + rays*light.y*.53);
                vec3 rgb = mix(vec3(.55,.81,1.),vec3(1.,.76,.49),smoothstep(.48,.93,light.x));
                gl_FragColor = vec4(mix(rgb,vec3(1.),core*.77), min(.94,alpha));
            }
        `,
    } );
    const points = new Points( geometry, material );
    points.frustumCulled = false;
    points.renderOrder = -10;
    const motion = window.matchMedia( '(prefers-reduced-motion: reduce)' );

    // Use one sky across the main map and both panes of a comparison.
    // Read the viewport only on resize. The two panes have different origins.
    function frame( screen, width, height, ratio ) {
        points.visible = !!screen;
        if ( !screen ) return;
        if ( flight ) {
            scale.value = ratio * Math.min( 1, 0.57 + Math.max( width, height ) / 2800 );
            geometry.setDrawRange( 0, Math.min( limit, Math.round( 3400 + ( width * height ) / 92 ) ) );
            return;
        }
        const { left, top } = screen.getBoundingClientRect();
        const w = window.innerWidth;
        const h = window.innerHeight;
        const span = Math.max( w, h );
        crop.set(
            ( 2 * span ) / width,
            ( 2 * span ) / height,
            ( w - left * 2 ) / width - 1,
            1 - ( h - top * 2 ) / height,
        );
        geometry.setDrawRange( 0, Math.min( limit, Math.round( ( span * span ) / 2900 ) ) );
        scale.value = ratio;
    }
    function follow( pose ) {
        if ( motion.matches ) return offset.set( 0, 0, 0 );
        offset.set(
            0.094 * Math.sin( pose.yaw ) + 0.048 * Math.tanh( pose.x ),
            -0.086 * Math.sin( pose.pitch ) - 0.048 * Math.tanh( pose.y ),
            -0.164 * Math.tanh( Math.log( pose.zoom ) ),
        );
    }
    return { points, frame, follow };
}
