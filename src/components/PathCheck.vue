<script setup>
import { computed } from 'vue';
import LeanReference from './LeanReference.vue';
import { confidenceReason, confidenceLabels } from '../contributions.js';
import { evidenceLink, reviewOutcome, rich, sourceReference, sourceStatus } from '../reading.js';

const { site } = defineProps( { site: Object } );
// Keep source transcription separate from checks of the mathematics.
const reviews = computed( () =>
    site.reviews.filter(
        ( review ) => review.purpose === 'correctness' || review.method === 'analytical',
    ),
);
const provisional = computed(
    () =>
        [ 'positive', 'fixed' ].includes( site.status ) &&
        reviews.value.some(
            ( r ) =>
                r.method === 'ai_review' &&
                ( site.status === 'fixed' ? r.correction : r.result === 'pass' ),
        ),
);
</script>

<template>
    <details class="path-check">
        <summary class="level">
            <i :class="site.section" aria-hidden="true"></i>
            <span>
                <span class="sr-only">Checks for {{ site.claim.paperId }} {{ site.code }} ·</span>
                {{ confidenceLabels[ site.status ] }} · v{{ site.claim.version }}
                <template v-if="provisional">· Provisional AI assessment</template>
            </span>
            <svg viewBox="0 0 16 16" aria-hidden="true">
                <path d="M3 6l5 5 5-5" />
            </svg>
        </summary>
        <p>{{ confidenceReason( site ) }}</p>
        <LeanReference v-if="site.section === 'theory'" :record="site.lean" />
        <p v-for="record in site.evidence" :key="record.id" class="recorded-evidence">
            <b>Recorded evidence</b>
            <span v-html="rich( record.scope )"></span>
            <span v-html="evidenceLink( record.url, record.kind )"></span>
        </p>
        <template v-for="review in reviews" :key="review.id">
            <p class="original-check">
                <b>
                    {{ review.method === 'ai_review' ? 'AI review' : 'Review' }} of v{{
                        site.claim.version
                    }}
                    · {{ reviewOutcome( review ) }}
                </b>
                <span v-html="rich( review.scope )"></span>
                <span v-if="review.method === 'analytical'" v-html="rich( review.notes )"></span>
            </p>
            <div v-if="review.correction" class="correction">
                <b>Proposed correction</b>
                <p v-html="rich( review.correction.statement )"></p>
                <template v-if="review.correction.assumptions?.length">
                    <b>Assumptions for the correction</b>
                    <ul>
                        <li
                            v-for="( condition, i ) in review.correction.assumptions"
                            :key="i"
                            v-html="rich( condition )"
                        ></li>
                    </ul>
                </template>
            </div>
        </template>
        <p class="check-source">
            <b v-html="sourceStatus( site.claim )"></b>
            <span v-html="rich( site.claim.sourceVersion )"></span>
            <span v-html="rich( site.claim.locator )"></span>
            <span v-html="sourceReference( site.claim )"></span>
        </p>
    </details>
</template>

<style scoped>
.path-check {
    font-size: 13px;
}
summary {
    display: flex;
    gap: 6px;
    align-items: center;
    list-style: none;
    padding: 4px 0;
    min-height: 30px;
    color: var(--muted);
    cursor: pointer;
}
summary::-webkit-details-marker {
    display: none;
}
summary:hover,
details[open] summary {
    color: var(--green);
}
summary i {
    width: 12px;
    height: 12px;
    flex-shrink: 0;
    background: var(--cell);
    border: 1px solid #77907c;
    border-radius: 3px;
}
i.numerical {
    border-radius: 50%;
}
svg {
    margin-left: auto;
    width: 16px;
    flex-shrink: 0;
    fill: none;
    stroke: currentColor;
    stroke-width: 1.6;
}
details[open] svg {
    transform: rotate(180deg);
}
p {
    margin: 5px 0 10px;
}
p > b,
p > span {
    display: block;
}
.correction {
    padding: 8px 10px;
    border-left: 2px solid var(--green);
    background: #edf7f1;
    margin-bottom: 10px;
}
.correction ul {
    padding-left: 18px;
    margin: 0;
}
.correction li {
    margin-top: 5px;
}
.check-source {
    color: var(--muted);
}
p :deep(a) {
    display: inline-block;
    min-height: 25px;
    padding-top: 4px;
}
</style>
