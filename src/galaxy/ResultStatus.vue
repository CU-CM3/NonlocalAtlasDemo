<script setup>
import { computed } from 'vue';
import { confidenceReason } from '../contributions.js';
import { rich } from '../reading.js';

const { site } = defineProps( { site: Object } );
const evidence = computed( () =>
    site.evidence.find( ( record ) => record.kind === 'numerical' && record.status === 'passed' ),
);
const review = computed( () =>
    site.assessments.find(
        ( item ) =>
            item.method === 'ai_review' &&
            ( site.status === 'fixed' ? item.correction : item.result === 'pass' ),
    ),
);
</script>

<template>
    <strong class="signal-label">
        <i aria-hidden="true">{{ site.signal.symbol }}</i>
        {{ site.statusLabel }}
    </strong>
    <slot />
    <p v-if="site.status === 'reproducible' && evidence" v-html="rich( evidence.scope )"></p>
    <p v-else-if="review && site.status === 'positive'">
        A provisional AI assessment supports this result under the stated assumptions.
    </p>
    <p v-else-if="review && site.status === 'fixed'">
        The AI assessment of the original statement
        {{ review.result === 'inconclusive' ? 'was inconclusive' : 'found a problem' }}. A separate
        check supports the proposed correction. The assessment is provisional.
    </p>
    <p v-else>{{ confidenceReason( site ) }}</p>
    <p
        v-if="site.building.via !== 'number' || site.building.names.length > 1"
        class="subtle record-label"
    >
        <template v-if="site.building.via === 'statement'">
            The statement and the source location give this number.
        </template>
        <template v-else-if="site.building.via === 'locator'">
            The source location starts with this label.
        </template>
        <template v-if="site.building.names.length > 1">
            This building covers the group in one record.
        </template>
    </p>
</template>

<style scoped>
.signal-label {
    color: var(--signal);
}
.signal-label i {
    font: 600 14px/1 var(--star-mono);
    margin-right: 4px;
}
</style>
