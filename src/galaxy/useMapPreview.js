import { computed, ref, useId, watch } from 'vue';
import { surveyBody } from './survey.js';

// A rail item, a keyboard focus and a pointer can all indicate different
// objects. Only one object at a time owns the temporary label on the map.
export function useMapPreview( props, { stage, targets, lines, pins, selector, diagram, arrows } ) {
    const tooltip = useId();
    const hovered = ref( '' );
    const focused = ref( '' );
    const held = ref( '' );
    const lastPlanet = ref( '' );
    const active = computed( () => props.preview || held.value || hovered.value || focused.value );
    const pointedRoute = computed( () =>
        active.value.startsWith( 'r-' ) ? active.value.slice( 2 ) : '',
    );
    const previewPin = computed( () => {
        const pin = pins.value.find( ( p ) => p.key === active.value );
        return held.value || pin?.site.code !== selector.value ? pin : null;
    } );
    const previewBody = computed( () => targets.value.find( ( p ) => p.key === active.value ) );
    const map = computed(
        () =>
            ( !props.selection?.origin &&
                [ 'system', 'galaxy', 'topic', 'bridge' ].includes( props.view.level ) ) ||
            ( props.view.level === 'surface' && active.value.startsWith( 'm-' ) ) ||
            ( !!props.view.resultPath && active.value.startsWith( 'record-' ) ),
    );
    const quickLinks = computed(
        () => ( map.value || !!props.selection ) && !props.view.timeline && !props.view.checks,
    );
    const shortcut = computed( () =>
        quickLinks.value && !held.value ? ( hovered.value ? 'click' : 'Enter' ) : '',
    );

    function pointAt( event ) {
        if ( event.pointerType === 'touch' || event.buttons ) return;
        const key = event.target.closest( '[data-map-key]' )?.dataset.mapKey || '';
        hovered.value = key;
        // Keep local lanes visible while the pointer travels onto one of them.
        if ( key && props.view.level === 'system' && !key.startsWith( 'r-' ) )
            lastPlanet.value = key.startsWith( 'p-' ) ? key.slice( 2 ) : '';
    }
    function leaveRoute( event ) {
        // Moving from a stroke to its arrow must keep the preview open.
        if ( event.relatedTarget?.dataset?.mapKey === event.currentTarget.dataset.mapKey ) return;
        hovered.value = '';
    }
    function onHold( target ) {
        const id = target.closest( '[data-map-key]' )?.dataset.mapKey;
        if ( !id ) return;
        held.value = id;
        return () => {
            held.value = '';
        };
    }
    function clear() {
        hovered.value = focused.value = held.value = lastPlanet.value = '';
    }

    // Suppress transient previews as the pointer crosses a route. Keyboard
    // focus and touch holds already identify the intended object.
    const ready = ref( '' );
    watch( [ active, map, () => props.preview ], ( [ key, visible, preview ], _, cleanup ) => {
        ready.value = '';
        if ( !visible || preview || !key ) return;
        if ( held.value || key === focused.value ) ready.value = key;
        else {
            const timer = setTimeout( () => {
                ready.value = key;
            }, 190 );
            cleanup( () => clearTimeout( timer ) );
        }
    } );
    const survey = computed( () => {
        if ( !ready.value || ready.value !== active.value || !map.value ) return;
        if ( props.view.level === 'surface' ) {
            const arrow = arrows.value.find( ( a ) => a.key === ready.value );
            if ( arrow )
                return {
                    key: arrow.key,
                    anchor: { ...arrow.marker, key: arrow.key, r: 12.5, edges: true },
                    passage: arrow.mention,
                    distance: arrow.distance,
                };
            return;
        }
        if ( diagram?.value ) {
            const line = diagram.value.lines.find( ( item ) => item.key === ready.value );
            if ( line )
                return {
                    key: line.key,
                    anchor: { ...line.center, r: 8 },
                    line,
                    record: line.record,
                };
            return;
        }
        if ( pointedRoute.value ) {
            const line = lines.value.find( ( item ) => item.key === pointedRoute.value );
            if ( !line ) return;
            if ( line.link && line.middle && ( props.view.bridge || props.view.topic ) ) {
                return {
                    key: 'l-' + line.key,
                    anchor: { ...line.center, r: 8 },
                    line,
                    papers: [ line.link.from, line.link.to ].map( ( id ) => props.atlas.planets.get( id ) ),
                };
            }
            if ( !line.bundle ) return;
            return {
                key: 'b-' + line.key,
                anchor: { ...( line.badge || line.center ), r: line.badge ? 16 : 4 },
                line,
            };
        }
        const body = previewBody.value;
        if ( !body ) return;
        return {
            key: body.key,
            anchor: {
                ...body,
                r: body.hit + 3,
                edges: !!body.planet && props.view.level === 'galaxy',
            },
            body,
            summary: surveyBody( body, props.routes, props.view.timeline ),
        };
    } );
    const adjoining = computed( () => {
        if ( !props.view.checks && props.view.level === 'galaxy' ) return survey.value?.summary;
    } );
    function dismiss() {
        if ( !survey.value || !stage.value?.querySelector( '.map-callout > svg' ) ) return false;
        ready.value = '';
        return true;
    }
    function tipFor( key ) {
        if ( key === active.value && ( survey.value || previewPin.value ) ) return tooltip;
    }
    return {
        active,
        hovered,
        focused,
        lastPlanet,
        pointedRoute,
        previewPin,
        previewBody,
        survey,
        adjoining,
        shortcut,
        quickLinks,
        tooltip,
        tipFor,
        pointAt,
        leaveRoute,
        onHold,
        clear,
        dismiss,
    };
}
