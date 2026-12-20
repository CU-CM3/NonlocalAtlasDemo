import { computed, onBeforeUnmount, onMounted, ref, watch } from 'vue';

// A leg starts with both records in view and ends over the next planet.
// The address identifies the step. A tab can also remember a paused frame.
export function useRoutePlayer( voyage, turn, select ) {
    const reduced = window.matchMedia( '(prefers-reduced-motion: reduce)' );
    const playing = ref( false );
    const progress = ref( 0 );
    const bearing = ref( 1 );
    const last = computed( () => voyage.value.step === voyage.value.trace.legs.length - 1 );
    const finished = computed( () => last.value && progress.value === 1 );
    let frame, timer, pending;

    function cancel() {
        cancelAnimationFrame( frame );
        clearTimeout( timer );
        frame = timer = undefined;
    }

    function pause() {
        const active = playing.value;
        pending = null;
        cancel();
        playing.value = false;
        return active;
    }

    function seek( position, handoff = 1 ) {
        pause();
        bearing.value = voyage.value.step ? Math.max( 0, Math.min( 1, handoff ) ) : 1;
        progress.value = Math.max( 0, Math.min( 1, position ) );
    }

    function forward( step ) {
        cancel();
        pending = step;
        select( step );
    }

    function arrived() {
        if ( last.value ) return pause();
        timer = window.setTimeout( () => forward( voyage.value.step + 1 ), 1530 );
    }

    function animate( value, length, ease, finish ) {
        const initial = value.value;
        if ( reduced.matches ) {
            value.value = 1;
            finish();
            return;
        }
        let start;
        // Continue at the same speed after pausing or moving the slider.
        const duration = Math.max( 280, length * ( 1 - initial ) );
        function fly( now ) {
            start ??= now;
            const t = Math.min( ( now - start ) / duration, 1 );
            value.value = t === 1 ? 1 : initial + ( 1 - initial ) * ( ease ? t * t * ( 3 - 2 * t ) : t );
            if ( t < 1 ) frame = requestAnimationFrame( fly );
            else finish();
        }
        frame = requestAnimationFrame( fly );
    }

    function launch() {
        if ( bearing.value < 1 && turn.value )
            return animate( bearing, turn.value.duration, false, launch );
        const depart = () => animate( progress, 2680, true, arrived );
        if ( progress.value === 0 ) timer = window.setTimeout( depart, 1450 );
        else depart();
    }

    function toggle() {
        if ( pause() || document.hidden ) return;
        playing.value = true;
        if ( finished.value ) {
            if ( voyage.value.step ) return forward( 0 );
            progress.value = 0;
        }
        if ( progress.value === 1 ) return forward( voyage.value.step + 1 );
        launch();
    }

    function jump( step ) {
        seek( 0 );
        if ( step !== voyage.value.step ) select( step );
    }

    watch( voyage, ( next, previous ) => {
        const follow = playing.value && pending === next.step;
        pause();
        progress.value = 0;
        bearing.value = follow && next.step === previous.step + 1 && !reduced.matches ? 0 : 1;
        if ( follow ) {
            playing.value = true;
            launch();
        }
    } );
    const listeners = new AbortController();
    onMounted( () => {
        const { signal } = listeners;
        document.addEventListener(
            'visibilitychange',
            () => {
                if ( document.hidden ) pause();
            },
            { signal },
        );
        window.addEventListener( 'pagehide', pause, { signal } );
        reduced.addEventListener( 'change', pause, { signal } );
    } );
    onBeforeUnmount( () => {
        listeners.abort();
        pause();
    } );
    return { playing, progress, bearing, finished, last, pause, toggle, seek, jump };
}
