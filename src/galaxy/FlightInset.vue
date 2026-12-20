<script setup>
import { computed } from 'vue';
import { homeCamera, project } from './layout.js';

const { layout, voyage, progress } = defineProps( {
    layout: Object,
    voyage: Object,
    progress: Number,
} );
const points = computed( () =>
    layout.bodies.map( ( body ) => ( {
        ...body,
        ...project( body.position, { width: 1440, height: 744 }, homeCamera ),
    } ) ),
);
const stops = computed( () =>
    voyage.trace.ids.map( ( id ) => points.value.find( ( body ) => body.planet?.id === id ) ),
);
const track = computed( () => stops.value.map( ( p ) => p.x + ',' + p.y ).join( ' ' ) );
const marker = computed( () => {
    const a = stops.value[ voyage.step ];
    const b = stops.value[ voyage.step + 1 ];
    return {
        x: a.x * ( 1 - progress ) + b.x * progress,
        y: a.y * ( 1 - progress ) + b.y * progress,
    };
} );
</script>

<template>
    <svg class="flight-inset" viewBox="0 0 1440 744" aria-hidden="true">
        <g v-for="p in points" :key="p.key">
            <ellipse
                v-if="p.system"
                :cx="p.x"
                :cy="p.y"
                :rx="p.extent"
                :ry="p.extent * 0.6"
                :stroke="p.color"
                stroke-width="6"
                fill="none"
                opacity=".36"
            />
            <circle
                :cx="p.x"
                :cy="p.y"
                :r="p.system ? 25 : 8"
                :fill="p.color"
                :opacity="p.system ? 1 : 0.56"
            />
        </g>
        <polyline
            :points="track"
            stroke="#bacee8"
            stroke-width="9"
            stroke-dasharray="12 16"
            fill="none"
        />
        <line
            :x1="stops[ voyage.step ].x"
            :y1="stops[ voyage.step ].y"
            :x2="stops[ voyage.step + 1 ].x"
            :y2="stops[ voyage.step + 1 ].y"
            stroke-width="12"
            stroke="#ffdd95"
        />
        <circle v-for="p in stops" :key="p.key" :cx="p.x" :cy="p.y" r="14" fill="#eefaff" />
        <circle
            :cx="marker.x"
            :cy="marker.y"
            r="37"
            stroke="#ffd084"
            stroke-width="12"
            fill="none"
        />
    </svg>
</template>
<style scoped>
.flight-inset {
    display: block;
    width: 100%;
    filter: drop-shadow(0 0 9px #7dc4fb4d);
}
</style>
