<script setup>
import { computed } from 'vue';
import { rich } from '../reading.js';

const { paper } = defineProps( { paper: { type: Object, required: true } } );
// Keep the qualifications and formulas in the first sentence of the paper's conclusion.
const finding = computed(
    () => ( paper.conclusion || paper.summary || '' ).split( /(?<=[.!?])\s+/, 1 )[ 0 ],
);
</script>

<template>
    <p class="space-authors">{{ paper.authors.join( ' · ' ) }}</p>
    <p v-if="finding" class="space-finding" v-html="rich( finding )"></p>
</template>

<style scoped>
.space-authors,
.space-finding {
    margin: 5px 0 0;
    font-size: 13px;
    line-height: 1.4;
    text-wrap: pretty;
    overflow-wrap: anywhere;
    color: var(--atlas-muted);
}
.space-finding {
    margin-top: 8px;
    color: var(--atlas-ink);
}
</style>
