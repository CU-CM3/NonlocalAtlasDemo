<script setup>
import { computed, inject, nextTick, ref, shallowRef } from 'vue';
import {
    isInteriorExperiment,
    rich,
    sourceReference,
    sourceResult,
    reviewOutcome,
    reviewSupport,
    textTitle,
} from '../reading.js';
import { recordedChecks, recordDetails } from '../evidence-reader.js';
import {
    confidenceReason,
    confidenceLabels as labels,
    resultDescription,
} from '../contributions.js';
import { matrixHref } from '../search-location.js';
import { resultRowsKey } from '../result-search.js';
import { pathFrom, readingGraph } from '../path-reader.js';
import { mountExperiment } from '../experiment.js';
import { galaxyHref } from '../router/index.js';
import SaveResult from './SaveResult.vue';
import LeanStep from './LeanStep.vue';
import { proofScopes, targetProof } from '../kernel.js';
import VerificationKey from './VerificationKey.vue';
import {
    markDescription,
    marks,
    numericalDetailMark,
    numericalMark,
    resultMarks,
} from '../verification.js';

const { section, results, initialId, prefix } = defineProps( {
    section: String,
    results: Array,
    initialId: String,
    prefix: { type: String, default: '' },
} );
const emit = defineEmits( [ 'select' ] );
const assessments = results.flatMap( ( item ) => item.assessments );
const counts = { pass: 0, fixed: 0, fail: 0, inconclusive: 0 };
for ( const row of assessments ) counts[ row.correction ? 'fixed' : row.result ]++;
const selected = shallowRef( results.find( ( item ) => item.claim.id === initialId ) );
const run = computed( () => selected.value && numericalDetailMark( selected.value ) );
const catalog = inject( resultRowsKey );
const modules = inject( 'leanModules', {} );
const kernel = inject( 'kernel', null );
const proofs = results.filter(
    ( { claim } ) =>
        section === 'theory' &&
        ( targetProof( kernel, claim.id ) || modules[ claim.paperId ]?.steps[ claim.id ] ),
);
function scopeLabel( item ) {
    const proof = targetProof( kernel, item.claim.id );
    return proof ? proofScopes[ proof.kind ].label : 'Earlier Lean version';
}
const paths = computed(
    () =>
        selected.value &&
        pathFrom( readingGraph( catalog.value ), { claim: selected.value.claim, section } ),
);
const otherChecks = computed( () =>
    selected.value?.reviews.filter( ( review ) => review.purpose !== 'correctness' ),
);
const preview = shallowRef( null );
const current = computed( () => preview.value || selected.value || results[ 0 ] );
const sectionId = prefix + section;
const panelId = sectionId + '-detail';
const panel = ref( null );
const step = ref( null );
let settings = {};

async function toggle( item, event ) {
    selected.value = selected.value === item ? null : item;
    preview.value = null;
    emit( 'select', selected.value ? { section, id: item.claim.id } : null );
    if ( !selected.value ) return;
    await nextTick();
    const node = panel.value;
    if ( !node || selected.value !== item ) return;
    if ( event?.detail === 0 )
        node.querySelector( '.selected-heading' )?.focus( { preventScroll: true } );
    const top = node.getBoundingClientRect().top;
    if ( top > Math.min( window.innerHeight * 0.3, 265 ) || top < 65 )
        node.scrollIntoView( { block: 'start' } );
}

async function showLean( item ) {
    if ( selected.value !== item ) await toggle( item );
    const details = panel.value?.querySelector( 'details.lean-step' );
    if ( !details || details.dataset.lean !== item.claim.id ) return;
    if ( details.open && details.classList.contains( 'release-step' ) ) {
        step.value?.bookmarkOpenProof();
    } else details.open = true;
    details.querySelector( 'summary' ).focus( { preventScroll: true } );
    details.scrollIntoView( { block: 'start' } );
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
            prefix ? sectionId + '-' : 'article-',
        );
}
</script>

<template>
    <section
        :id="sectionId"
        class="contribution-section"
        :class="{ 'empty-section': !results.length }"
        :aria-labelledby="sectionId + '-title'"
    >
        <h2 :id="sectionId + '-title'" tabindex="-1">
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
                        {{ counts.pass }} possibly correct
                    </span>
                    <span v-if="counts.fixed" data-status="fixed">
                        {{ counts.fixed }} possibly correct after fix
                    </span>
                    <span v-if="counts.fail" data-status="concern">
                        {{ counts.fail }} {{ counts.fail === 1 ? 'concern' : 'concerns' }}
                    </span>
                    <span v-if="counts.inconclusive" data-status="inconclusive">
                        {{ counts.inconclusive }} inconclusive
                    </span>
                </summary>
                <p>
                    Each AI assessment is provisional. Read its scope to see which source and
                    assumptions it covers. Some checks cover only an abstract or excerpt. A concern
                    can flag a proof gap or a missing assumption even if the conclusion holds. Pale
                    green applies only to a proposed correction. The original assessment stays on
                    record. Medium green marks preliminary support for the original statement. Dark
                    green indicates a supported verdict or passed analytical evidence.
                </p>
            </details>
            <VerificationKey :rows="results" />
            <details v-if="proofs.length" class="lean-jumps">
                <summary>Lean code · {{ proofs.length }} of {{ results.length }} results</summary>
                <button
                    v-for="item in proofs"
                    :key="item.claim.id"
                    type="button"
                    :aria-controls="panelId"
                    :aria-current="selected === item ? 'true' : undefined"
                    :title="textTitle( item.claim.title )"
                    :aria-label="
                        item.code +
                        ' · ' +
                        item.claim.number +
                        ' · ' +
                        scopeLabel( item ) +
                        ' · ' +
                        textTitle( item.claim.title )
                    "
                    @click="showLean( item )"
                >
                    {{ item.code }} · {{ item.claim.number }} · {{ scopeLabel( item ) }}
                </button>
            </details>
            <div class="matrix-row" @pointerleave="preview = null">
                <div class="result-matrix">
                    <button
                        v-for="item in results"
                        :key="item.claim.id"
                        type="button"
                        class="result-cell"
                        :data-status="item.status"
                        :data-claim="item.claim.id"
                        :title="
                            ( item.numbering.caption || item.code ) + ' · ' + markDescription( item )
                        "
                        :data-current="item === current"
                        :aria-expanded="selected === item"
                        :aria-controls="panelId"
                        @pointerenter="$event.pointerType !== 'touch' && ( preview = item )"
                        @focus="preview = item"
                        @blur="preview = null"
                        @click="toggle( item, $event )"
                    >
                        {{ item.code }}
                        <span v-if="resultMarks( item ).length" class="tile-marks" aria-hidden="true">
                            <i v-for="kind in resultMarks( item )" :key="kind" :data-check="kind"></i>
                        </span>
                        <span class="sr-only">
                            <template v-if="item.numbering.caption">
                                · {{ item.numbering.caption }}
                            </template>
                            · {{ textTitle( item.claim.title ) }} · {{ resultDescription( item ) }}
                        </span>
                    </button>
                </div>
                <button
                    type="button"
                    class="result-preview"
                    :data-status="current.status"
                    :aria-expanded="selected === current"
                    :aria-controls="panelId"
                    @click="toggle( current, $event )"
                >
                    <span>
                        <small>
                            {{ current.claim.paperId }}
                            {{ current.code }} ·
                            {{
                                current.numbering.caption ||
                                ( section === 'theory' ? 'Theoretical result' : 'Numerical work' )
                            }}
                            · {{ resultDescription( current ) }}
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
                    <p tabindex="-1" class="selected-heading">
                        <span>
                            {{ selected.code }} · {{ selected.claim.number }} ·
                            {{ selected.claim.id }}
                        </span>
                        <strong v-html="rich( selected.claim.title )"></strong>
                    </p>
                    <div class="result-actions">
                        <SaveResult :row="{ claim: selected.claim, section }" />
                        <a
                            :href="
                                matrixHref(
                                    { claim: selected.claim, section },
                                    undefined,
                                    step?.selected,
                                )
                            "
                        >
                            Result matrix
                        </a>
                        <a v-if="paths" :href="paths.href">Result paths ({{ paths.count }})</a>
                        <a
                            :href="
                                galaxyHref(
                                    'paper',
                                    selected.claim.paperId,
                                    section,
                                    selected.claim.id,
                                )
                            "
                        >
                            Galaxy
                        </a>
                    </div>
                    <p class="confidence-reason" :data-status="selected.status">
                        <strong>{{ labels[ selected.status ] }}</strong>
                        {{ confidenceReason( selected ) }}
                    </p>
                    <p v-if="run" class="run-note">
                        <span class="check-tag" :data-check="run">
                            {{ marks[ run ].label }}
                        </span>
                        {{ marks[ run ].hint }}
                    </p>
                    <LeanStep
                        v-if="section === 'theory' && !selected.lean?.kind"
                        ref="step"
                        :key="'gap-' + selected.claim.id"
                        :claim="selected.claim"
                        :section="section"
                    />
                    <details
                        class="paper-statement"
                        :open="
                            ( section === 'numerical'
                                ? !numericalMark( selected )
                                : !selected.lean?.kind ) &&
                            !selected.assessments.some( ( a ) => a.correction )
                        "
                    >
                        <summary>
                            {{
                                selected.claim.extractionStatus === 'repaired_statement'
                                    ? 'Revised statement and assumptions'
                                    : 'Original statement and assumptions'
                            }}
                        </summary>
                        <div v-html="sourceResult( selected.claim, sectionId + '-' )"></div>
                    </details>
                    <LeanStep
                        v-if="section === 'numerical' || selected.lean?.kind"
                        ref="step"
                        :key="selected.claim.id"
                        :claim="selected.claim"
                        :section="section"
                    />
                    <template v-for="assessment in selected.assessments" :key="assessment.id">
                        <div
                            v-if="assessment.correction"
                            class="atlas-correction"
                            data-status="fixed"
                        >
                            <strong>Proposed atlas correction · Possibly correct after fix</strong>
                            <p v-html="rich( assessment.correction.statement )"></p>
                            <template v-if="assessment.correction.assumptions.length">
                                <h4>Changed assumptions</h4>
                                <ul>
                                    <li
                                        v-for="condition in assessment.correction.assumptions"
                                        :key="condition"
                                        v-html="rich( condition )"
                                    ></li>
                                </ul>
                            </template>
                            <details>
                                <summary>Reasoning and AI check</summary>
                                <p v-html="rich( assessment.correction.reasoning )"></p>
                                <h4>AI check</h4>
                                <p v-html="rich( assessment.correction.check )"></p>
                            </details>
                            <small>
                                {{ assessment.correction.locator }}
                                <span v-html="sourceReference( selected.claim )"></span>
                            </small>
                        </div>
                        <div
                            class="agent-assessment"
                            :data-result="assessment.result"
                            :data-status="assessment.result === 'pass' ? 'positive' : null"
                        >
                            <strong>
                                {{
                                    assessment.correction
                                        ? 'Original AI assessment'
                                        : 'AI assessment'
                                }}
                                · {{ reviewOutcome( assessment ) }}
                            </strong>
                            <p v-html="rich( assessment.notes )"></p>
                            <small v-html="rich( assessment.scope )"></small>
                            <div
                                v-if="assessment.calculation || assessment.sourceUrl"
                                v-html="reviewSupport( assessment )"
                            ></div>
                        </div>
                    </template>
                    <details
                        v-if="otherChecks.length"
                        :open="[ 'refuted', 'supported' ].includes( selected.status )"
                    >
                        <summary>
                            {{
                                selected.status === 'supported'
                                    ? 'Supporting argument'
                                    : 'Other recorded checks'
                            }}
                        </summary>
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
