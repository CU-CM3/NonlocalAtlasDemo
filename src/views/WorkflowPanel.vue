<script setup>
import { computed, nextTick, ref } from 'vue';
import { rich, isInteriorExperiment, safeExternalUrl } from '../reading.js';
import { auditCards, edgeTitle } from '../item-inspector.js';
import { paperText } from '../paper-relations.js';

const { data } = defineProps( { data: Object } );
const papers = new Map( data.papers.map( ( paper ) => [ paper.id, paper ] ) );
const emit = defineEmits( [ 'open-paper', 'search' ] );
const step = ref( 0 );
const detail = ref( null );
const stages = [
    [ 'Discover papers', 'Inspect candidates and citation counts' ],
    [ 'Select core papers', 'Cover the relevant theory and methods' ],
    [ 'Find related papers', 'Follow citations and shared methods' ],
    [ 'Check links', 'Compare source references with DOI records' ],
    [ 'Review claims', 'Inspect results and rerun examples' ],
];
const core = data.papers.filter( ( p ) => p.tier === 'core' );
const related = data.papers.filter( ( p ) => p.tier === 'secondary' );
const citations = data.edges.filter( ( edge ) => edge.kind === 'cites' );
const citationAudits = new Map(
    citations.map( ( edge ) => [
        edge.id,
        data.audits.filter( ( audit ) => audit.targetType === 'edge' && audit.targetId === edge.id ),
    ] ),
);
const matchedCount = citations.filter( ( edge ) =>
    citationAudits
        .get( edge.id )
        .some( ( audit ) => audit.method === 'crossref_metadata' && audit.result === 'matched' ),
).length;
const theorems = core.reduce( ( total, paper ) => total + ( paper.theoremIndex?.length || 0 ), 0 );
const experiments = data.evidence.filter( isInteriorExperiment );
const visiblePapers = computed( () =>
    step.value === 2 ? related : [ 1, 4 ].includes( step.value ) ? core : [],
);

async function goToStep( index ) {
    step.value = index;
    await nextTick();
    detail.value.scrollTop = 0;
    const button = document.querySelector( `[data-step="${index}"]` );
    button.focus( { preventScroll: true } );
    button.scrollIntoView( { block: 'nearest' } );
}
</script>

<template>
    <section aria-labelledby="workflow-title" id="workflow-panel" class="workflow-panel">
        <header class="workflow-intro"><h1 id="workflow-title">Workflow</h1></header>
        <div class="workflow-layout">
            <nav id="workflow-stages" class="workflow-stages" aria-label="Research workflow steps">
                <button
                    v-for="( [ title, description ], index ) in stages"
                    :key="title"
                    class="stage-card"
                    :class="{ active: step === index }"
                    :data-step="index"
                    aria-controls="workflow-detail"
                    :aria-current="step === index ? 'step' : undefined"
                    @click="goToStep( index )"
                >
                    <strong>{{ title }}</strong>
                    <small>{{ description }}</small>
                </button>
            </nav>
            <div
                ref="detail"
                id="workflow-detail"
                class="workflow-detail"
                role="region"
                aria-label="Selected step"
                tabindex="0"
            >
                <div class="workflow-position">Step {{ step + 1 }} / {{ stages.length }}</div>
                <template v-if="step === 0">
                    <h2>Discover papers</h2>
                    <p>{{ data.scope.discoveryNote || data.scope.topic }}</p>
                    <button data-open-agent @click="emit( 'search' )">Open paper search</button>
                </template>
                <template v-else-if="step === 1">
                    <h2>{{ core.length }} core {{ core.length === 1 ? 'paper' : 'papers' }}</h2>
                    <p v-if="data.scope.selectionNote">{{ data.scope.selectionNote }}</p>
                </template>
                <template v-else-if="step === 2">
                    <h2>
                        {{ related.length }} related {{ related.length === 1 ? 'paper' : 'papers' }}
                    </h2>
                    <p v-if="data.scope.relatedNote">{{ data.scope.relatedNote }}</p>
                </template>
                <template v-else-if="step === 3">
                    <h2>{{ citations.length }} citations in primary sources</h2>
                    <p>
                        {{ matchedCount }} of {{ citations.length }} citation records have a
                        Crossref match.
                    </p>
                    <details v-for="edge in citations" :key="edge.id" class="relation-detail">
                        <summary>{{ edgeTitle( edge, papers ) }}</summary>
                        <p
                            v-html="
                                rich( paperText( edge.connectionDetail || edge.rationale, papers ) )
                            "
                        ></p>
                        <p>{{ edge.locator }}</p>
                        <a :href="safeExternalUrl( edge.source )" target="_blank" rel="noopener">
                            Primary source
                        </a>
                        <div
                            v-if="citationAudits.get( edge.id ).length"
                            v-html="auditCards( citationAudits.get( edge.id ), papers )"
                        ></div>
                    </details>
                </template>
                <template v-else>
                    <h2>{{ data.claims.length }} results and contributions</h2>
                    <p v-if="theorems">Core papers list {{ theorems }} theorems.</p>
                    <p>Open a paper to inspect its results, assumptions, and review evidence.</p>
                </template>
                <button
                    v-for="paper in visiblePapers"
                    :key="paper.id"
                    class="paper-row"
                    :data-select="paper.id"
                    @click="emit( 'open-paper', paper.id )"
                >
                    <span>
                        <strong>{{ paper.shortTitle }}</strong>
                        <small>{{ paper.year }} · {{ paper.cluster }}</small>
                    </span>
                    <span>
                        {{ paper.citationCount ?? '—' }}
                        <small>Crossref citations</small>
                    </span>
                </button>
                <template v-if="step === 4">
                    <button
                        v-for="( experiment, index ) in experiments"
                        :key="experiment.id"
                        :id="index === 0 ? 'open-experiment' : undefined"
                        @click="
                            emit( 'open-paper', experiment.claimId, 2, {
                                evidenceId: 'evidence:' + experiment.id,
                            } )
                        "
                    >
                        Open numerical experiment
                        <span v-if="experiments.length > 1">· {{ experiment.summary }}</span>
                    </button>
                </template>
                <div class="step-actions">
                    <button id="prev-step" :disabled="step === 0" @click="goToStep( step - 1 )">
                        Previous
                    </button>
                    <button
                        id="next-step"
                        :disabled="step === stages.length - 1"
                        @click="goToStep( step + 1 )"
                    >
                        Next
                    </button>
                </div>
            </div>
        </div>
    </section>
</template>
