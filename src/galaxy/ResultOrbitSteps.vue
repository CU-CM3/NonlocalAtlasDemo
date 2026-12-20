<script setup>
import { resultOrbitHref } from './location.js';
import MapIcon from './MapIcon.vue';

const { path, stop } = defineProps( { path: Object, stop: Number } );
const emit = defineEmits( [ 'visit' ] );

function jump( index ) {
    if ( path.nodes[ index ] && index !== stop ) emit( 'visit', resultOrbitHref( path, index ) );
}
</script>

<template>
    <div class="result-cursor" role="group" aria-label="Follow the result path">
        <button
            type="button"
            aria-label="Previous result stop"
            :aria-disabled="!stop"
            @click="jump( stop - 1 )"
        >
            <MapIcon name="previous" />
        </button>
        <select
            aria-label="Result stop"
            :value="stop"
            :title="path.nodes[ stop ].site.textTitle"
            @change="jump( $event.target.selectedIndex )"
        >
            <option v-for="( row, i ) in path.nodes" :key="row.key" :value="i">
                {{ row.key }} · {{ i + 1 }}/{{ path.nodes.length }}
            </option>
        </select>
        <button
            type="button"
            aria-label="Next result stop"
            :aria-disabled="stop === path.nodes.length - 1"
            @click="jump( stop + 1 )"
        >
            <MapIcon name="next" />
        </button>
    </div>
</template>

<style scoped>
.result-cursor {
    display: flex;
    min-width: 0;
    align-items: center;
    background: #0a1c30;
    border: 1px solid var(--star-edge);
    border-radius: 6px;
}
.galaxy-trail .result-cursor button {
    display: grid;
    flex: none;
    place-items: center;
    width: 34px;
    height: 32px;
}
.result-cursor button[aria-disabled='true'] {
    color: var(--star-muted);
    opacity: 0.53;
    cursor: default;
}
.result-cursor select {
    min-width: 0;
    font: 600 13px var(--star-mono);
    padding: 0 2px;
    height: 32px;
    background: #0a1c30;
    border: none;
    color: var(--star-ink);
    cursor: pointer;
    text-overflow: ellipsis;
}
@container surface-bar (width < 370px) {
    .result-cursor select {
        font-size: 12px;
        padding: 0;
    }
    .galaxy-trail .result-cursor button {
        width: 30px;
        min-width: 30px;
        padding-inline: 0;
    }
}
</style>
