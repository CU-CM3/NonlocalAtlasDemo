import {
    Color,
    InstancedBufferAttribute,
    InstancedMesh,
    Object3D,
    PlaneGeometry,
    ShaderMaterial,
    Vector3,
} from 'three';

// A small patch follows the curvature of the planet under each building.
// In each patch, one unit is the radius of the octagonal foundation. The
// light direction stays in view space when the observer turns the planet.
function groundMaterial( sunlight, deck ) {
    return new ShaderMaterial( {
        uniforms: { sunlight: { value: sunlight } },
        defines: deck ? { DECK: 1, ROUND_DECK: Number( deck.section === 'numerical' ) } : {},
        transparent: !deck,
        depthWrite: !!deck,
        vertexShader: `
            uniform vec3 sunlight;
            attribute vec3 structure;
            attribute float emphasis;
            varying vec3 receiver;
            varying vec3 light;
            varying float exposure;
            varying vec3 volume;
            varying vec3 tint;
            varying float strength;
            void main() {
                vec3 origin = instanceMatrix[3].xyz;
                float size = length(instanceMatrix[0].xyz);
                mat3 basis = mat3(instanceMatrix) / size;
                vec3 sun = sunlight * mat3(modelViewMatrix);
                light = sun * basis;
                #ifdef DECK
                vec3 point = origin + basis * position * size;
                receiver = position;
                exposure = light.z;
                #else
                // Extend the patch only down-sun. Its narrow side still
                // covers the whole foundation, including its rim lights.
                vec2 axis = dot(light.xy,light.xy) > .0001 ? -normalize(light.xy) : vec2(0.,1.);
                vec2 along = mat2(axis.y, -axis.x, axis.x, axis.y) * (position.xy + vec2(0.,.76));
                vec3 normal = normalize(origin + basis * vec3(along,0.) * size);
                vec3 point = normal * length(origin);
                receiver = (point - origin) * basis / size;
                exposure = dot(sun, normal);
                point *= 1.003;
                #endif
                volume = structure;
                tint = instanceColor;
                strength = emphasis;
                gl_Position = projectionMatrix * modelViewMatrix * vec4(point, 1.);
            }
        `,
        fragmentShader: `
            varying vec3 receiver;
            varying vec3 light;
            varying float exposure;
            varying vec3 volume;
            varying vec3 tint;
            varying float strength;
            ${deck?.shader || ''}

            // Intersect the ray towards the sun with the height interval of
            // a cylinder. The closest point in that interval sets its shade.
            float shade(vec3 solid, vec2 slope, float blur) {
                vec2 a = receiver.xy + slope * (solid.y - receiver.z);
                vec2 edge = slope * (solid.z - solid.y);
                float t = clamp(-dot(a, edge) / max(.0001, dot(edge, edge)), 0., 1.);
                float gap = length(a + t * edge) - solid.x;
                return 1. - smoothstep(-blur, blur, gap);
            }

            void main() {
                float r = length(receiver.xy);
                float pixel = min(.25, max(.004, fwidth(r)));
                float contact = .75 * (1. - smoothstep(.65, 1.44, r));
                vec2 slope = light.xy / max(.09, light.z);
                float building = shade(volume, slope, .15 + pixel);
                float base = shade(vec3(.98, 0., .23), slope, .095 + pixel);
                float shadeOnGround = max(building, base) * smoothstep(.02,.48,exposure);
                float shadow = max(contact, .59 * shadeOnGround * (1. - smoothstep(1.85,2.76,r)));

                // Eight recessed strips indicate the current selection.
                // Below a pixel they merge into a continuous base light.
                float lamp = 0.;
                if (strength > 0. && r > .68 && r < 1.50) {
                    float arc = abs(fract(atan(receiver.y,receiver.x) * 1.27324) - .5);
                    float strip = 1. - smoothstep(.34,.42,arc);
                    strip = mix(strip, 1., smoothstep(.04,.15,pixel));
                    float band = abs(r - 1.145);
                    float width = max(.029, .62 * pixel);
                    lamp = strength * (.87 * strip * (1. - smoothstep(0., width + pixel, band))
                        + .115 * exp2(-6. * band) * (1. - smoothstep(.21,.35,band)));
                }
                #ifdef DECK
                vec3 color = platform(shadow);
                gl_FragColor = vec4(mix(color, tint, lamp), 1.);
                #else
                float alpha = lamp + shadow * (1. - lamp);
                vec3 color = mix(vec3(.002,.005,.018), tint, lamp / max(.0001, alpha));
                gl_FragColor = vec4(color, alpha);
                #endif
                #include <colorspace_fragment>
            }
        `,
    } );
}

// Approximate the mass of each building without another shadow render pass.
// The dish has a raised bowl. The narrow antenna does not cast a solid shadow.
function silhouette( site ) {
    if ( site.section === 'numerical' ) return [ 0.67, 0.78, 1.25 ];
    return site.building.shape === 'tower' ? [ 0.44, 0.24, 1.99 ] : [ 0.63, 0.22, 1.23 ];
}

export function groundLights( sites, sunlight, deck ) {
    // Limit the error from the chords on large plots in the link view.
    const large = sites.some( ( p ) => p.size > 0.19 * Math.hypot( ...p.position ) );
    const geometry =
        deck?.geometry || new PlaneGeometry( 3.36, 4.88, large ? 10 : 7, large ? 14 : 10 );
    const lighting = new InstancedBufferAttribute( new Float32Array( sites.length ), 1 );
    const shapes = sites.flatMap( ( item ) => silhouette( item.site ) );
    geometry.setAttribute( 'structure', new InstancedBufferAttribute( new Float32Array( shapes ), 3 ) );
    geometry.setAttribute( 'emphasis', lighting );
    const mesh = new InstancedMesh( geometry, groundMaterial( sunlight, deck ), sites.length );
    const patch = new Object3D();
    const z = new Vector3( 0, 0, 1 );
    sites.forEach( ( { site, normal, position, size }, i ) => {
        patch.quaternion.setFromUnitVectors( z, new Vector3( ...normal ) );
        patch.position.fromArray( position );
        patch.scale.setScalar( size );
        patch.updateMatrix();
        mesh.setMatrixAt( i, patch.matrix );
        mesh.setColorAt( i, new Color( site.signal.color ) );
    } );
    let previous;
    function mark( selected ) {
        if ( previous === selected ) return;
        previous = selected;
        let dirty = false;
        sites.forEach( ( { key }, i ) => {
            const value = Math.fround( selected?.get( key ) || 0 );
            if ( lighting.getX( i ) === value ) return;
            lighting.setX( i, value );
            dirty = true;
        } );
        if ( dirty ) lighting.needsUpdate = true;
    }
    return { mesh, mark };
}
