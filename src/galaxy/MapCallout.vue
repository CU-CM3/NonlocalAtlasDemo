<script setup>
import { computed, onBeforeUnmount, onMounted, ref, shallowRef } from 'vue';
import { placeCallout } from './callout.js';

const { layout, anchor, obstacles, tint } = defineProps( {
    layout: Object,
    anchor: Object,
    obstacles: Array,
    tint: String,
} );
const card = ref( null );
const size = shallowRef( { width: 0, height: 0 } );
const spot = computed( () => placeCallout( layout, anchor, size.value, obstacles ) );
const position = computed( () =>
    spot.value ? { left: spot.value.x + 'px', top: spot.value.y + 'px' } : { visibility: 'hidden' },
);
let observer;
onMounted( () => {
    // The headings can wrap. Measure the actual text and repeat if the font
    // or the available width changes while the reader inspects the map.
    const measure = () => {
        size.value = { width: card.value.offsetWidth, height: card.value.offsetHeight };
    };
    measure();
    observer = new ResizeObserver( measure );
    observer.observe( card.value );
} );
onBeforeUnmount( () => observer?.disconnect() );
</script>

<template>
    <div class="map-callout" role="tooltip" :style="{ '--tint': tint }">
        <svg
            v-if="spot && !anchor.detached"
            aria-hidden="true"
            width="100%"
            height="100%"
            fill="none"
            stroke="currentColor"
        >
            <slot name="labels" :box="{ ...spot, w: size.width, h: size.height }" />
            <line :x1="spot.startX" :y1="spot.startY" :x2="spot.endX" :y2="spot.endY" />
            <circle :cx="spot.startX" :cy="spot.startY" r="2.2" fill="#091728" />
        </svg>
        <div ref="card" class="chart-note" :style="position"><slot /></div>
    </div>
</template>

<style scoped>
.map-callout {
    position: absolute;
    inset: 0;
    z-index: 10;
    pointer-events: none;
    color: var(--tint);
    font-size: 12px;
    line-height: 1.35;
}
.chart-note {
    position: absolute;
    transform: translate(-50%, -50%);
    width: min(var(--note-width, 288px), 100% - 20px);
    padding: 12px 15px;
    color: var(--star-ink);
    background: linear-gradient(110deg, #10253df7, #060f20f5);
    box-shadow: 0 10px 28px #0008;
    border: 1px solid color-mix(in srgb, var(--tint) 42%, transparent);
    border-left: 3px solid var(--tint);
    border-radius: 5px;
}
.short-note .chart-note {
    padding: 6px 10px;
}
.compact-note .chart-note {
    padding: 3px 8px;
}
.short-note.compact-note .chart-note {
    padding: 2px 7px;
}
@media (max-width: 600px), (max-height: 450px) {
    .chart-note {
        padding: 8px 12px;
    }
}
</style>
