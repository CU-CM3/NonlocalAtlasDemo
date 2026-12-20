import { Mesh, PlaneGeometry, Scene, ShaderMaterial, Vector2, FramebufferTexture } from 'three';
import lattice from './lattice.glsl?raw';
import fragment from './air.frag?raw';

// Render the district from its own moving camera. Composite it over the
// orbital view during the short interval when the two landmarks coincide.
// Reuse the same color format and anti-aliasing for both cameras. Only
// the color buffer is retained while we draw the second view.
export function atmospherePass( renderer, camera, texture ) {
    const size = new Vector2();
    const uniforms = {
        lattice: { value: texture },
        street: { value: null },
        amount: { value: 0 },
        extent: { value: new Vector2() },
        radius: { value: 0 },
    };
    const material = new ShaderMaterial( {
        uniforms,
        vertexShader: `
            varying vec2 at;
            void main() {
                at = uv;
                gl_Position = vec4(position.xy,0.,1.);
            }
        `,
        fragmentShader: lattice + fragment,
        depthWrite: false,
        depthTest: false,
        transparent: true,
    } );
    const scene = new Scene();
    const plane = new Mesh( new PlaneGeometry( 2, 2 ), material );
    plane.frustumCulled = false;
    scene.add( plane );

    function render( { amount, radius, source }, paintGround, paintOrbit ) {
        renderer.getDrawingBufferSize( size );
        const image = uniforms.street.value?.image;
        if ( !image || image.width !== size.x || image.height !== size.y ) {
            release();
            uniforms.street.value = new FramebufferTexture( size.x, size.y );
        }
        paintGround();
        renderer.copyFramebufferToTexture( uniforms.street.value );
        paintOrbit();
        uniforms.extent.value.set( source.width, source.height );
        uniforms.amount.value = amount;
        uniforms.radius.value = radius;
        const clear = renderer.autoClear;
        renderer.autoClear = false;
        try {
            renderer.render( scene, camera );
        } finally {
            renderer.autoClear = clear;
        }
    }
    function release() {
        uniforms.street.value?.dispose();
        uniforms.street.value = null;
    }
    function dispose() {
        release();
        plane.geometry.dispose();
        material.dispose();
    }
    renderer.compile( scene, camera );
    return { render, release, dispose };
}
