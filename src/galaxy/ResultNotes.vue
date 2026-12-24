<script setup>
import { computed, reactive } from 'vue';
import LeanStep from '../components/LeanStep.vue';
import { reviewOutcome, reviewSupport, rich, richList } from '../reading.js';

const { site } = defineProps( { site: Object } );
const claim = computed( () => site.claim );
const correction = computed( () => site.assessments.find( ( review ) => review.correction )?.correction );
const reviews = computed( () => site.assessments.filter( ( row ) => row.method === 'ai_review' ) );
const analysis = computed( () => site.reviews.filter( ( row ) => row.method === 'analytical' ) );

// Some results contain dozens of formulas. Convert only what the reader opens.
const opened = reactive( new Set() );
function toggle( id, event ) {
    if ( event.currentTarget.open ) opened.add( id );
    else opened.delete( id );
}
</script>

<template>
    <LeanStep :key="claim.id" :claim="claim" :section="site.section" />
    <details
        v-for="check in analysis"
        :key="check.id"
        class="result-note analysis"
        @toggle="toggle( check.id, $event )"
    >
        <summary>Analytical review · {{ check.result }}</summary>
        <template v-if="opened.has( check.id )">
            <h4>{{ check.reviewer }}</h4>
            <p v-html="rich( check.notes )"></p>
            <p class="subtle" v-html="rich( check.scope )"></p>
        </template>
    </details>
    <details v-if="correction" class="result-note proposed" @toggle="toggle( 'fix', $event )">
        <summary>Proposed correction</summary>
        <template v-if="opened.has( 'fix' )">
            <p v-html="rich( correction.statement )"></p>
            <template v-if="correction.assumptions?.length">
                <h4>Revised assumptions</h4>
                <div class="conditions" v-html="richList( correction.assumptions )"></div>
            </template>
            <template v-if="correction.reasoning">
                <h4>Reason for the change</h4>
                <p v-html="rich( correction.reasoning )"></p>
            </template>
            <template v-if="correction.check">
                <h4>Check of the proposed correction</h4>
                <p v-html="rich( correction.check )"></p>
            </template>
            <p v-if="correction.locator" class="subtle">{{ correction.locator }}</p>
        </template>
    </details>
    <details class="result-note statement" @toggle="toggle( 'source', $event )">
        <summary>Statement and scope</summary>
        <template v-if="opened.has( 'source' )">
            <h4 v-if="correction">Original statement</h4>
            <p v-html="rich( claim.statement )"></p>
            <template v-if="claim.assumptions?.length">
                <h4>Assumptions · {{ claim.assumptions.length }}</h4>
                <div class="conditions" v-html="richList( claim.assumptions )"></div>
            </template>
            <h4>Scope</h4>
            <p v-html="rich( claim.scope )"></p>
            <p class="subtle">{{ claim.locator }}</p>
        </template>
    </details>
    <details
        v-for="review in reviews"
        :key="review.id"
        class="result-note assessment"
        @toggle="toggle( review.id, $event )"
    >
        <summary>
            {{ review.correction ? 'Original AI assessment' : 'AI assessment' }} ·
            {{ reviewOutcome( review ) }}
        </summary>
        <template v-if="opened.has( review.id )">
            <h4>
                {{ review.correction ? 'Check of the original statement' : 'Scope of the check' }}
            </h4>
            <p v-html="rich( review.scope )"></p>
            <h4>Review notes</h4>
            <p v-html="rich( review.notes )"></p>
            <div v-if="review.calculation || review.sourceUrl" v-html="reviewSupport( review )"></div>
            <p class="subtle">The AI assessment is provisional.</p>
        </template>
    </details>
    <details
        v-if="claim.notation?.length"
        class="result-note notation"
        @toggle="toggle( 'symbols', $event )"
    >
        <summary>Notation · {{ claim.notation.length }}</summary>
        <div v-if="opened.has( 'symbols' )" v-html="richList( claim.notation )"></div>
    </details>
</template>

<style scoped>
.result-note {
    border-top: 1px solid var(--star-edge);
    overflow-wrap: anywhere;
}
.result-note summary {
    cursor: pointer;
    padding-block: 10px;
    line-height: 1.45;
}
.result-note summary:hover {
    color: var(--star-ink);
}
.result-note :deep(ul) {
    padding-left: 20px;
    margin: 4px 0 14px;
}
.result-note :deep(li) {
    margin-block: 8px;
}
.result-note :deep(li::marker) {
    color: var(--star-muted);
}
</style>
