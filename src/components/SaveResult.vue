<script setup>
import { computed, inject } from 'vue';
import { packetKey } from '../packet-selection.js';
import { textTitle } from '../reading.js';

const { row, compact } = defineProps( { row: Object, compact: Boolean } );
const packet = inject( packetKey, null );
const saved = computed( () => packet?.has( row ) );
</script>

<template>
    <span v-if="packet" class="save-result">
        <button
            type="button"
            class="save-to-packet"
            :aria-label="
                ( saved ? 'Remove from packet' : 'Save to packet' ) +
                ' · ' +
                textTitle( row.claim.title )
            "
            :aria-pressed="saved"
            @click="packet.toggle( row )"
        >
            {{ saved ? '✓ Saved' : 'Save to packet' }}
        </button>
        <button
            v-if="saved && !compact"
            class="view-packet"
            type="button"
            aria-haspopup="dialog"
            @click="packet.show( $event.currentTarget )"
        >
            View packet
        </button>
    </span>
</template>

<style scoped>
.save-result {
    display: inline-flex;
    align-items: center;
    flex-wrap: wrap;
    gap: 6px;
}
button {
    color: var(--green);
    font-size: 13px;
    line-height: 1.5;
    padding: 5px 10px;
    border-color: #bfd3c9;
}
button[aria-pressed='true'] {
    background: #e4f1ea;
}
.view-packet {
    border-color: transparent;
    text-decoration: underline;
    text-underline-offset: 3px;
}
@media (max-width: 840px) {
    button {
        min-height: 38px;
    }
}
</style>
