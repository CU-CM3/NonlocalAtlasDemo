// WebKit can count a lost canvas until garbage collection. A comparison only
// needs two. Reuse their contexts during a quick round trip between maps.
const idle = new Set();

export function takeRenderer() {
    for ( const slot of idle ) {
        slot.remove();
        if ( !slot.gl.isContextLost() ) return slot;
        slot.renderer.dispose();
    }
}

export function releaseRenderer( gl, renderer ) {
    const { canvas } = gl;
    const page = canvas.ownerDocument;
    if ( gl.isContextLost() || page.hidden || idle.size >= 2 ) return renderer.dispose();

    // Drop every mesh, the old layout and the display-sized drawing buffer
    // now. Retain no scene controls, Vue components or animation callbacks.
    canvas.remove();
    renderer.clearLayout();
    const timer = setTimeout( expire, 2000 );
    const slot = { gl, renderer, remove };
    function remove() {
        clearTimeout( timer );
        page.removeEventListener( 'visibilitychange', expire );
        page.defaultView.removeEventListener( 'pagehide', expire );
        idle.delete( slot );
    }
    function expire() {
        remove();
        renderer.dispose();
    }
    page.addEventListener( 'visibilitychange', expire );
    page.defaultView.addEventListener( 'pagehide', expire );
    idle.add( slot );
}
