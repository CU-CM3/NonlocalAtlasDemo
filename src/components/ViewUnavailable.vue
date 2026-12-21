<script setup>
import { computed, inject } from 'vue';
import { packetKey } from '../packet-selection.js';
import { researchPacket } from '../research-packet.js';
import { downloadJson } from '../download.js';

const { home, help, name, map } = defineProps( {
    name: String,
    help: String,
    home: Boolean,
    map: Boolean,
} );
// The packet editor can itself be the missing view. Keep the download
// available even when storage is blocked and a reload would lose the work.
const packet = inject( packetKey, null );
const saved = computed( () => packet?.saved.value || [] );
function download() {
    downloadJson( 'atlas-research-packet.json', researchPacket( saved.value, location.href ) );
}
function reload() {
    location.reload();
}
</script>

<template>
    <div :class="map ? 'network-empty' : 'atlas-loading'" role="alert">
        <strong>The {{ name }} could not load.</strong>
        {{ help }}
        <p v-if="saved.length && packet.temporary.value">
            Reloading will clear these temporary results. Download them first.
        </p>
        <div class="recovery-actions">
            <button v-if="saved.length" type="button" @click="download">
                Download {{ saved.length }} saved {{ saved.length === 1 ? 'result' : 'results' }}
            </button>
            <button type="button" @click="reload">Reload page</button>
            <a v-if="home" href="./">Return to the paper map</a>
        </div>
    </div>
</template>

<style scoped>
.recovery-actions {
    display: flex;
    align-items: center;
    flex-wrap: wrap;
    gap: 8px 12px;
    margin-top: 12px;
    font-size: 14px;
    line-height: 1.5;
}
.network-empty {
    top: 50%;
    transform: translateY(-50%);
    max-height: calc(100% - 136px);
    overflow: auto;
}
.network-empty .recovery-actions {
    justify-content: center;
}
</style>
