<script setup>
import { inject } from 'vue';
import { packetKey } from '../packet-selection.js';
import { savedPath } from './location.js';
import SaveResult from '../components/SaveResult.vue';

const { site, partner } = defineProps( { site: Object, partner: Object } );
const packet = inject( packetKey, null );
const emit = defineEmits( [ 'visit' ] );
function show() {
    const focus = site && packet.has( site ) ? site : undefined;
    const other = focus && partner && packet.has( partner ) ? partner : undefined;
    emit( 'visit', savedPath( focus, other ) );
}
</script>

<template>
    <div v-if="packet" class="saved-tools" :class="{ 'for-site': site }">
        <SaveResult v-if="site" :row="site" compact />
        <button
            v-if="!site || packet.saved.value.length"
            class="show-saved"
            type="button"
            :aria-label="'Map saved results · ' + packet.saved.value.length + ' in packet'"
            title="Map the results in your research packet"
            @click="show"
        >
            Saved map
            <span>{{ packet.saved.value.length }}</span>
        </button>
        <small v-if="site && packet.temporary.value && packet.has( site )" role="status">
            Temporary selection. Export the packet before leaving this page.
        </small>
    </div>
</template>

<style scoped>
.saved-tools {
    display: flex;
    align-items: center;
    gap: 6px;
    flex-wrap: wrap;
}
.saved-tools.for-site {
    margin: 9px 0;
}
.saved-tools :deep(.save-result) {
    max-width: 100%;
}
.saved-tools :deep(.save-to-packet),
.show-saved {
    display: inline-flex;
    justify-content: center;
    align-items: center;
    font-size: 13px;
    line-height: 1.4;
    min-height: 34px;
    max-width: 100%;
    overflow-wrap: anywhere;
    padding: 5px 9px;
    color: var(--star-accent);
    border: 1px solid var(--star-edge);
    background: transparent;
    border-radius: 5px;
}
.saved-tools :deep(.save-to-packet[aria-pressed='true']) {
    background: #143950;
    border-color: #477490;
    color: var(--star-ink);
}
.show-saved {
    gap: 7px;
    border-color: transparent;
    white-space: normal;
}
.show-saved span {
    font: 600 12px/1.5 var(--star-mono);
}
small {
    flex-basis: 100%;
    color: var(--star-muted);
    font-size: 12px;
}
</style>
