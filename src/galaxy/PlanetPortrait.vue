<script setup>
import { ref, watchPostEffect } from 'vue';
import { planetScale } from './planetSizes.js';
import { pixels, showPortrait } from './portraits.js';

const { planet } = defineProps( { planet: Object } );
const canvas = ref( null );
watchPostEffect( ( stop ) => {
    if ( canvas.value ) stop( showPortrait( canvas.value, planet ) );
} );
</script>

<template>
    <span
        aria-hidden="true"
        class="planet-portrait"
        :data-portrait="planet.id"
        :style="{ '--scale': planetScale( planet ), '--surface': planet.surface[ 1 ] }"
    >
        <canvas :key="planet.id" ref="canvas" :width="pixels" :height="pixels"></canvas>
    </span>
</template>

<style scoped>
.planet-portrait {
    display: inline-grid;
    place-items: center;
    width: var(--space, 44px);
    height: var(--space, 44px);
    flex: none;
    pointer-events: none;
}
canvas {
    width: calc(var(--unit, 26px) * var(--scale));
    height: calc(var(--unit, 26px) * var(--scale));
    border-radius: 50%;
    box-shadow:
        0 0 0 0.5px #a6e3ff47,
        0 0 10px #83c9ff23;
}
canvas:not([data-ready]) {
    background: radial-gradient(circle at 29% 27%, #e2f6ff, var(--surface) 31%, #031225 80%);
}
</style>
