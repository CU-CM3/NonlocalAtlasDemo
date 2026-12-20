import { ref, watch, onBeforeUnmount } from 'vue';
import { clamp } from './layout.js';

// The slider has a stop at the 3D year view. Update the address on release
// or arrival only. Recording every intermediate frame could flood history.
export function useMapPlayer( initial, commit ) {
    const progress = ref( initial.value );
    const moving = ref( false );
    const reduced = window.matchMedia( '(prefers-reduced-motion: reduce)' );
    let timer, frame;

    function pause() {
        clearTimeout( timer );
        cancelAnimationFrame( frame );
        const wasMoving = moving.value;
        moving.value = false;
        return wasMoving;
    }
    function seek( value ) {
        pause();
        progress.value = clamp( value, 0, 200 );
    }
    function save() {
        seek( Math.round( progress.value ) );
        commit( progress.value );
    }
    function move( target, tour ) {
        const from = progress.value;
        const duration = ( tour ? 2750 : 710 ) * Math.sqrt( Math.abs( target - from ) / 100 );
        let start;
        function advance( now ) {
            start ??= now;
            const t = reduced.matches || !duration ? 1 : Math.min( 1, ( now - start ) / duration );
            if ( t < 1 ) {
                progress.value = from + ( target - from ) * t * t * ( 3 - 2 * t );
                frame = requestAnimationFrame( advance );
                return;
            }
            progress.value = target;
            if ( tour && target === 100 ) timer = setTimeout( () => move( 200, true ), 1950 );
            else save();
        }
        moving.value = true;
        if ( reduced.matches ) advance( 0 );
        else frame = requestAnimationFrame( advance );
    }
    function jump( target ) {
        pause();
        move( target, false );
    }
    function toggle() {
        if ( moving.value ) return save();
        if ( progress.value === 200 ) progress.value = 0;
        moving.value = true;
        const target = progress.value < 100 ? 100 : 200;
        timer = setTimeout( () => move( target, true ), !progress.value || reduced.matches ? 1150 : 0 );
    }
    function hidden() {
        if ( document.hidden ) pause();
    }
    function dismiss() {
        if ( !moving.value ) return false;
        save();
        return true;
    }
    watch( initial, seek );
    document.addEventListener( 'visibilitychange', hidden );
    window.addEventListener( 'pagehide', pause );
    reduced.addEventListener( 'change', pause );
    onBeforeUnmount( () => {
        pause();
        document.removeEventListener( 'visibilitychange', hidden );
        window.removeEventListener( 'pagehide', pause );
        reduced.removeEventListener( 'change', pause );
    } );
    return { progress, moving, pause, seek, save, toggle, jump, dismiss };
}
