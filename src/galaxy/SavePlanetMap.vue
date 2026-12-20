<script setup>
import { h, render } from 'vue';
import { download } from '../download.js';
import { hemisphereMaps, hemispherePanels } from './hemispheres.js';
import PlanetMapSheet from './PlanetMapSheet.vue';
import MapIcon from './MapIcon.vue';

const { planet, selection, charts } = defineProps( {
    planet: Object,
    selection: Object,
    charts: Array,
} );

function save() {
    const pair = selection ? '-' + selection.from.code + '-' + selection.to.code : '';
    const name = 'atlas-' + planet.id + pair + '.svg';
    const maps = charts || hemispherePanels( hemisphereMaps( planet ) );
    // Use vector shapes and text. No canvas readback, WebGL or external
    // assets are needed. Create the full-size sheet only for this download.
    const holder = document.createElement( 'div' );
    try {
        render( h( PlanetMapSheet, { planet, selection, maps } ), holder );
        const svg = new XMLSerializer().serializeToString( holder.firstElementChild );
        download( name, svg, 'image/svg+xml;charset=utf-8' );
    } finally {
        render( null, holder );
    }
}
</script>

<template>
    <button
        type="button"
        class="action secondary save-planet"
        :data-save-globe="planet.id"
        @click="save"
    >
        <MapIcon name="download" />
        {{ selection ? 'Save this pair' : 'Save planet map' }} (SVG)
    </button>
</template>

<style scoped>
button.save-planet {
    display: flex;
    margin: 14px auto 0;
    min-height: 38px;
    padding: 5px 12px;
    font-size: 14px;
}
</style>
