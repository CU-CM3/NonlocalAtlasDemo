<script setup>
import { computed, nextTick, ref, shallowRef } from 'vue';
import { isInteriorExperiment, rich, sourceResult, reviewOutcome } from '../reading.js';
import { recordedChecks, recordDetails } from '../evidence-reader.js';
import { mountExperiment } from '../experiment.js';

const { section, results, initialId } = defineProps( {
    section: String,
    results: Array,
    initialId: String,
} );
const labels = {
    unchecked: 'Unchecked',
    inconclusive: 'Inconclusive',
    concern: 'Concern',
    refuted: 'Refuted',
    positive: 'Some support',
    supported: 'Supported',
    expert: 'Expert approved',
    lean: 'Lean verified',
    reproducible: 'Reproducible',
};
const assessments = results.flatMap( ( item ) => item.assessments );
const counts = {
    pass: assessments.filter( ( row ) => row.result === 'pass' ).length,
    fail: assessments.filter( ( row ) => row.result === 'fail' ).length,
    inconclusive: assessments.filter( ( row ) => row.result === 'inconclusive' ).length,
};
const selected = shallowRef( results.find( ( item ) => item.claim.id === initialId ) );
const otherChecks = computed( () =>
    selected.value?.reviews.filter( ( review ) => review.purpose !== 'correctness' ),
);
const preview = shallowRef( null );
const current = computed( () => preview.value || selected.value || results[ 0 ] );
const panelId = section + '-detail';
const panel = ref( null );
let settings = {};

async function toggle( item ) {
    selected.value = selected.value === item ? null : item;
    preview.value = null;
    if ( !selected.value ) return;
    await nextTick();
    if ( panel.value.getBoundingClientRect().top > window.innerHeight - 140 )
        panel.value.closest( 'section' ).scrollIntoView();
}

function collapse() {
    panel.value.closest( 'section' ).querySelector( '.result-cell[aria-expanded=true]' ).focus();
    toggle( selected.value );
}

function mountDemo( element ) {
    if ( element && !element.childElementCount )
        mountExperiment(
            element,
            settings,
            ( value ) => {
                settings = value;
            },
            'article-',
        );
}
</script>

<template>
    <section
        :id="section"
        class="contribution-section"
        :class="{ 'empty-section': !results.length }"
        :aria-labelledby="section + '-title'"
    >
        <h2 :id="section + '-title'" tabindex="-1">
            {{ section === 'theory' ? 'Theoretical contributions' : 'Numerical contributions' }}
            <small>{{ results.length }}</small>
        </h2>
        <p v-if="!results.length" class="no-results">
            No {{ section === 'theory' ? 'theoretical' : 'numerical' }} results recorded.
        </p>
        <template v-else>
            <details v-if="assessments.length" class="assessment-summary">
                <summary>
                    <strong>AI assessment</strong>
                    <span v-if="counts.pass" data-status="positive">
                        {{ counts.pass }} likely sound
                    </span>
                    <span v-if="counts.fail" data-status="concern">
                        {{ counts.fail }} {{ counts.fail === 1 ? 'concern' : 'concerns' }}
                    </span>
                    <span v-if="counts.inconclusive" data-status="inconclusive">
                        {{ counts.inconclusive }} inconclusive
                    </span>
                </summary>
                <p>
                    AI agents checked the listed results against the selected version. A concern can
                    apply to a proof step or a missing assumption even if the conclusion holds.
                    These judgments are provisional. Select a square to read the reasoning.
                </p>
            </details>
            <div class="matrix-row" @pointerleave="preview = null">
                <div class="result-matrix">
                    <button
                        v-for="( item, i ) in results"
                        :key="item.claim.id"
                        type="button"
                        class="result-cell"
                        :data-status="item.status"
                        :data-claim="item.claim.id"
                        :data-current="item === current"
                        :aria-expanded="selected === item"
                        :aria-controls="panelId"
                        @pointerenter="$event.pointerType !== 'touch' && ( preview = item )"
                        @focus="preview = item"
                        @blur="preview = null"
                        @click="toggle( item )"
                    >
                        {{ i + 1 }}
                        <span class="sr-only">
                            · {{ item.claim.number }} · {{ item.claim.title }} ·
                            {{ labels[ item.status ] }}
                        </span>
                    </button>
                </div>
                <button
                    type="button"
                    class="result-preview"
                    :data-status="current.status"
                    :aria-expanded="selected === current"
                    :aria-controls="panelId"
                    @click="toggle( current )"
                >
                    <span>
                        <small>
                            <template v-if="results.length > 1">
                                {{ results.indexOf( current ) + 1 }} ·
                            </template>
                            {{
                                current.claim.extractionStatus === 'derived_example'
                                    ? 'Atlas example'
                                    : current.claim.number || 'Result'
                            }}
                            · {{ labels[ current.status ] }}
                        </small>
                        <span class="preview-title" v-html="rich( current.claim.title )"></span>
                    </span>
                    <span class="preview-action">
                        {{ selected === current ? 'Hide details' : 'Show details' }}
                    </span>
                </button>
            </div>
            <div :id="panelId" ref="panel" class="result-detail" :hidden="!selected">
                <template v-if="selected" :key="selected.claim.id">
                    <div
                        v-for="assessment in selected.assessments"
                        :key="assessment.id"
                        class="agent-assessment"
                        :data-result="assessment.result"
                    >
                        <strong>AI assessment · {{ reviewOutcome( assessment ) }}</strong>
                        <p v-html="rich( assessment.notes )"></p>
                        <small v-html="rich( assessment.scope )"></small>
                    </div>
                    <div v-html="sourceResult( selected.claim, section + '-' )"></div>
                    <details v-if="otherChecks.length">
                        <summary>Other recorded checks</summary>
                        <div v-html="recordedChecks( otherChecks, selected.claim.id )"></div>
                    </details>
                    <div
                        v-for="evidence in selected.evidence"
                        :key="evidence.id"
                        class="evidence-result"
                    >
                        <div v-html="recordDetails( { kind: evidence.kind, evidence } )"></div>
                        <div
                            v-if="isInteriorExperiment( evidence )"
                            :ref="mountDemo"
                            class="experiment"
                        ></div>
                    </div>
                    <button type="button" class="collapse-result" @click="collapse">
                        Collapse result
                    </button>
                </template>
            </div>
        </template>
    </section>
</template>
