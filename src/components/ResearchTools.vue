<script setup>
import { computed, nextTick, ref, shallowRef, watch } from 'vue';
import BriefActions from './BriefActions.vue';
import { comparisonHref, paperHref } from '../router/index.js';
import {
    linkedPapers,
    paperResults,
    preferredResult,
    researchBrief,
    researchTasks,
    restoreBrief,
} from '../research-tools.js';

const { page, index, selection, external } = defineProps( {
    page: Object,
    index: Object,
    selection: Object,
    external: Array,
} );
const results = paperResults( page );
const neighbors = linkedPapers( page, index );
const restored = restoreBrief( location.hash, page, index, results, neighbors );
const missingSelection = ref( !!restored?.unavailable );
const form = ref( null );
async function startNewBrief() {
    missingSelection.value = false;
    await nextTick();
    form.value?.querySelector( 'select' )?.focus();
}
const neighbor = shallowRef( restored?.neighbor || neighbors[ 0 ] );
const initialResult = results.find(
    ( row ) =>
        row.claim.id === page.claimId && ( !page.claimSection || row.section === page.claimSection ),
);
const result = shallowRef( restored?.result || initialResult || results[ 0 ] );
const initialTask = result.value ? 'review' : 'questions';
const task = ref( [ 'compare', 'questions' ].includes( restored?.task ) ? restored.task : initialTask );
const question = ref( restored?.question || '' );
const includeQuestion = ref( false );
watch( question, () => ( includeQuestion.value = false ) );
const linkedResults = computed( () =>
    task.value === 'compare' ? paperResults( index.resolve( paperHref( neighbor.value.paper.id ) ) ) : [],
);
const linkedResult = shallowRef( restored?.linkedResult );
watch( [ linkedResults, result ], ( [ rows, focus ] ) => {
    linkedResult.value = preferredResult( rows, neighbor.value?.links || [], focus );
} );
watch(
    () => selection,
    ( value ) => {
        if ( !value ) return;
        const row = results.find(
            ( item ) => item.section === value.section && item.claim.id === value.id,
        );
        if ( row ) result.value = row;
    },
    { immediate: true },
);

const brief = computed( () =>
    researchBrief( {
        paper: page.paper,
        result: result.value,
        task: task.value === 'review' ? result.value.section : task.value,
        neighbor: neighbor.value,
        linkedResult: linkedResult.value,
        question: question.value,
        includeQuestion: includeQuestion.value,
        external,
        base: location.origin + location.pathname,
    } ),
);
</script>

<template>
    <details class="research-tools" :open="!!restored">
        <summary>
            <svg viewBox="0 0 24 24" aria-hidden="true">
                <path d="M8 3h8v4H8zM8 5H5v16h14V5h-3M9 12h6m-6 4h4" />
            </svg>
            Research agent tools
        </summary>
        <div v-if="missingSelection" class="brief">
            <p>The current Atlas data cannot restore the selection in this link.</p>
            <button type="button" @click="startNewBrief">Start a new brief</button>
        </div>
        <div v-else ref="form" class="brief">
            <p>Prepare a task for your agent. These tools run in your browser.</p>
            <label v-if="results.length">
                Result
                <select v-model="result">
                    <option v-for="row in results" :key="row.label" :value="row">
                        {{ row.label }}
                    </option>
                </select>
            </label>
            <p v-else>The Atlas has no results for this paper. The brief includes its summary.</p>
            <label>
                Task
                <select v-model="task">
                    <option v-if="result" value="review">
                        {{ researchTasks[ result.section ].label }}
                    </option>
                    <option v-if="neighbors.length" value="compare">
                        {{ researchTasks.compare.label }}
                    </option>
                    <option value="questions">{{ researchTasks.questions.label }}</option>
                </select>
            </label>
            <template v-if="task === 'compare'">
                <label>
                    Linked paper
                    <select v-model="neighbor" :title="neighbor.paper.title">
                        <option v-for="row in neighbors" :key="row.paper.id" :value="row">
                            {{ row.paper.shortTitle }} ({{ row.paper.year }})
                        </option>
                    </select>
                </label>
                <label v-if="linkedResults.length">
                    Linked result
                    <select v-model="linkedResult">
                        <option v-for="row in linkedResults" :key="row.label" :value="row">
                            {{ row.label }}
                        </option>
                    </select>
                </label>
                <p v-else>
                    The Atlas has no results for this linked paper. The brief includes its summary.
                </p>
                <p v-if="linkedResult">
                    <a
                        :href="
                            paperHref(
                                neighbor.paper.id,
                                linkedResult.claim.id,
                                linkedResult.section,
                            )
                        "
                    >
                        {{ neighbor.paper.shortTitle }} · {{ linkedResult.claim.title }}
                    </a>
                    · {{ brief.comparison.result.confidence }}
                </p>
                <a v-if="result && linkedResult" :href="comparisonHref( result, linkedResult )">
                    View results side by side
                </a>
            </template>
            <label>
                Research question (optional)
                <textarea
                    v-model="question"
                    rows="2"
                    maxlength="240"
                    autocomplete="off"
                    spellcheck="false"
                    placeholder="Which assumptions can we relax?"
                ></textarea>
            </label>
            <label v-if="question.trim()" class="share-question">
                <input type="checkbox" v-model="includeQuestion" />
                Include this question in the brief link
            </label>
            <BriefActions :brief="brief" />
        </div>
    </details>
</template>

<style scoped>
.research-tools {
    margin-top: 12px;
    font-size: 14px;
}
summary {
    display: flex;
    align-items: center;
    gap: 10px;
    padding: 10px 0;
    color: var(--green);
    font-weight: 600;
    list-style: none;
}
summary::-webkit-details-marker {
    display: none;
}
summary::after {
    content: '';
    width: 7px;
    height: 7px;
    margin: -3px 4px 0 auto;
    border: solid currentColor;
    border-width: 0 1.5px 1.5px 0;
    transform: rotate(45deg);
}
details[open] summary::after {
    transform: rotate(225deg);
}
.brief {
    display: grid;
    grid-template-columns: minmax(0, 1fr);
    gap: 10px;
}
p {
    margin: 0;
    font-size: 13px;
    color: var(--muted);
}
select,
textarea {
    display: block;
    width: 100%;
    margin-top: 4px;
    font: inherit;
    padding: 8px;
    color: var(--atlas-ink);
    background-color: white;
    border: 1px solid #becac5;
    border-radius: 5px;
}
select {
    text-overflow: ellipsis;
}
textarea {
    resize: vertical;
    font-size: 13px;
}
.share-question {
    display: flex;
    align-items: baseline;
    gap: 6px;
    font-size: 13px;
}
@media (max-width: 1230px) {
    .research-tools {
        order: 1;
        margin: -16px 0 14px;
    }
}
</style>
