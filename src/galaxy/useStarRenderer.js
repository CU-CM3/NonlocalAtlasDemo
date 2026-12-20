import { onBeforeUnmount, onMounted, ref, watch } from 'vue';
import { releaseRenderer, takeRenderer } from './rendererCache.js';

let createRenderer;

// The projected map and its controls remain live while the GPU starts,
// when WebGL is unavailable and while the browser restores a lost context.
export function useStarRenderer( layer, layout, pose, isVisible, lights ) {
    const quality = ref( 'loading' );
    const listeners = new AbortController();
    const { signal } = listeners;
    let renderer, gl, startup, scale, densityListener;

    function dispose( reuse = false ) {
        if ( signal.aborted ) return;
        listeners.abort();
        densityListener?.abort();
        cancelAnimationFrame( startup );
        if ( renderer && reuse ) releaseRenderer( gl, renderer );
        else if ( renderer ) renderer.dispose();
        else if ( gl && !gl.isContextLost() ) gl.getExtension( 'WEBGL_lose_context' )?.loseContext();
        renderer = null;
        gl = null;
    }

    function fallback() {
        if ( signal.aborted ) return;
        quality.value = 'fallback';
        dispose();
    }

    function lost( event ) {
        event.preventDefault();
        quality.value = 'fallback';
        // The browser owns the lost context. Release the old Three.js objects
        // and keep the restoration listener until the reader leaves the scene.
        renderer?.dispose();
        renderer = null;
    }

    function draw() {
        if ( !renderer || !layout.value || !isVisible() || document.hidden || gl.isContextLost() )
            return;
        try {
            trackResolution();
            renderer.draw( layout.value, pose.value, lights.value, layer.value.parentElement );
            quality.value = 'webgl';
        } catch {
            fallback();
        }
    }

    // Moving the window to another display can change pixel density without
    // changing the map's CSS dimensions or triggering a ResizeObserver.
    function trackResolution() {
        const ratio = window.devicePixelRatio || 1;
        if ( ratio === scale ) return;
        scale = ratio;
        densityListener?.abort();
        densityListener = new AbortController();
        const query = window.matchMedia( '(resolution: ' + scale + 'dppx)' );
        query.addEventListener( 'change', checkResolution, { signal: densityListener.signal } );
    }
    function checkResolution() {
        if ( scale !== ( window.devicePixelRatio || 1 ) ) draw();
    }

    async function initialize( defer ) {
        if ( signal.aborted ) return;
        try {
            const spare = takeRenderer();
            // Paint a projected map before a cold shader compilation. A
            // returning reader can use the previous context on frame one.
            if ( defer && !spare ) {
                startup = requestAnimationFrame( () => {
                    startup = requestAnimationFrame( () => initialize( false ) );
                } );
                return;
            }
            const canvas = spare?.gl.canvas || document.createElement( 'canvas' );
            layer.value.append( canvas );
            renderer = spare?.renderer;
            gl =
                spare?.gl ||
                canvas.getContext( 'webgl2', {
                    alpha: true,
                    antialias: true,
                    powerPreference: 'low-power',
                } );
            if ( !gl ) return fallback();
            canvas.addEventListener( 'webglcontextlost', lost, { signal } );
            createRenderer ||= ( await import( './StarRenderer.js' ) ).createRenderer;
            if ( signal.aborted ) return;
            function start() {
                if ( signal.aborted || gl.isContextLost() ) return;
                try {
                    renderer ||= createRenderer( canvas, gl );
                    draw();
                } catch {
                    fallback();
                }
            }
            canvas.addEventListener( 'webglcontextrestored', start, { signal } );
            document.addEventListener( 'visibilitychange', draw, { signal } );
            // Some hosts report the new ratio without a media query event.
            // Check again on activation or input. Never poll an idle scene.
            for ( const name of [ 'resize', 'focus', 'pointerdown', 'keydown' ] )
                window.addEventListener( name, checkResolution, { signal } );
            start();
        } catch {
            fallback();
        }
    }

    watch( [ layout, pose, lights ], draw, { flush: 'post' } );
    onMounted( () => initialize( true ) );
    onBeforeUnmount( () => dispose( true ) );
    return { draw, quality };
}
