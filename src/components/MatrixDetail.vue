<script setup>
import { computed, ref, provide, watch } from 'vue';
import { confidenceReason, confidenceLabels } from '../contributions.js';
import {
    comparisonHref,
    galaxyHref,
    galaxyResultHref,
    linkHref,
    paperHref,
    pathReaderHref,
} from '../router/index.js';
import { matrixHref, resultKey } from '../search-location.js';
import { resultHref } from '../result-search.js';
import { relationTypes } from '../paper-relations.js';
import { paperGroupName } from '../paper-groups.js';
import { rich, textTitle } from '../reading.js';
import ResultNotes from '../galaxy/ResultNotes.vue';
import MatchEvidence from './MatchEvidence.vue';
import SaveResult from './SaveResult.vue';
import LeanStep from './LeanStep.vue';
import { marks, numericalDetailMark } from '../verification.js';

const { row, catalog, visible, first, requested } = defineProps( {
    requested: String,
    row: Object,
    catalog: Map,
    visible: Map,
    paths: Object,
    mentions: Map,
    first: Object,
    inline: Boolean,
} );
const emit = defineEmits( [ 'open', 'choose', 'compare', 'close', 'reveal', 'proof' ] );
const { paper, claim, code, section, status } = row;
const run = computed( () => numericalDetailMark( row ) );
const declaration = ref( requested || '' );
provide( 'matrixDeclaration', declaration );
const selectionKey = ref( 0 );
watch(
    () => requested,
    ( name ) => {
        if ( declaration.value === name ) return;
        declaration.value = name || '';
        selectionKey.value++;
    },
);
watch( declaration, ( name ) => {
    if ( name && name !== requested && row.lean?.declarations.some( ( item ) => item.name === name ) )
        emit( 'proof', { focus: resultKey( row ), proof: name } );
} );
const area = paperGroupName( paper );
const assessments = row.reviews.filter( ( review ) => review.purpose === 'correctness' );
const assessment = assessments.some(
    ( review ) =>
        review.method === 'ai_review' &&
        ( ( status === 'positive' && review.result === 'pass' ) ||
            ( status === 'fixed' && review.correction ) ),
);
const hasReview = assessments.length > 0 || row.reviews.some( ( r ) => r.method === 'analytical' );
const selected = computed( () => first && resultKey( first ) === resultKey( row ) );
const hiddenPartners = computed( () => row.related?.some( ( { key } ) => !visible.has( key ) ) );
function partnerTitle( other ) {
    return rich( [ other.numbering.caption, other.claim.title ].filter( Boolean ).join( ' · ' ) );
}
const groups = new Map();
for ( const { key, links } of row.related || [] ) {
    const other = catalog.get( key );
    const id = other.paper.id;
    if ( !groups.has( id ) ) groups.set( id, [] );
    groups.get( id ).push( { key, other, links } );
}
</script>

<template>
    <section id="matrix-detail" :class="{ inline }" aria-labelledby="matrix-heading">
        <header>
            <button
                class="result-address"
                title="Locate this cell in the matrix"
                type="button"
                @click="emit( 'reveal' )"
            >
                {{ paper.id }} {{ code }}
            </button>
            <span>{{ section === 'theory' ? 'Theory' : 'Numerical' }}</span>
            <span v-if="row.numbering.caption">{{ row.numbering.caption }}</span>
            <button v-if="inline" type="button" class="close-detail" @click="emit( 'close' )">
                Close
            </button>
        </header>
        <h3 id="matrix-heading" v-html="rich( claim.title )"></h3>
        <a class="source-paper" :href="paperHref( paper.id )" @click="emit( 'open', $event )">
            {{ paper.shortTitle }} · {{ paper.year }}
        </a>
        <div class="confidence-line" :data-status="status">
            <strong>{{ confidenceLabels[ status ] }}</strong>
            <span v-if="assessment">Provisional AI assessment</span>
        </div>
        <p class="qualification">
            {{ confidenceReason( row ) }}
        </p>
        <div class="matrix-actions">
            <a
                :href="resultHref( row, declaration )"
                class="read-result"
                @click="emit( 'open', $event )"
            >
                Read result
            </a>
            <a
                :href="galaxyHref( 'paper', paper.id, section, claim.id )"
                @click="emit( 'open', $event )"
            >
                <svg viewBox="0 0 24 24" aria-hidden="true">
                    <circle cx="12" cy="12" r="7" />
                    <ellipse cx="12" cy="12" rx="13" ry="3" transform="rotate(-36 12 12)" />
                </svg>
                Galaxy
            </a>
            <button type="button" :aria-pressed="!!selected" @click="emit( 'compare', row, $event )">
                {{ selected ? 'Remove' : 'Compare' }}
            </button>
            <SaveResult :row="row" compact />
        </div>
        <p v-if="run">
            <span class="check-tag" :data-check="run">
                {{ marks[ run ].label }}
            </span>
            {{ marks[ run ].hint }}
        </p>
        <p class="scope" v-html="rich( claim.scope )"></p>
        <p v-if="claim.locator" class="locator">{{ claim.locator }}</p>
        <div v-if="hasReview" class="matrix-review">
            <ResultNotes
                :key="selectionKey"
                :site="{ section, claim, assessments, reviews: row.reviews }"
            />
        </div>
        <LeanStep v-else :key="selectionKey" :claim="claim" :section="section" />
        <p class="system-link">
            Star system ·
            <a
                :href="galaxyHref( 'system', area )"
                :aria-label="'Explore ' + area + ' in Galaxy'"
                @click="emit( 'open', $event )"
            >
                {{ area }}
                <span aria-hidden="true">→</span>
            </a>
        </p>
        <a v-if="paths" class="trace-results" :href="paths.href" @click="emit( 'open', $event )">
            Result paths · {{ paths.count }}
            {{ paths.count === 1 ? 'destination' : 'destinations' }}
            <span aria-hidden="true">→</span>
        </a>
        <MatchEvidence :row="row" />
        <section v-if="mentions.size" aria-labelledby="text-mentions-heading">
            <h4 id="text-mentions-heading">Text mentions in {{ paper.id }}</h4>
            <p class="basis">Open a passage to see why one result names the other.</p>
            <div
                v-for="{ key, other, label } in mentions.values()"
                :key="key"
                class="named-result text-peer"
            >
                <button
                    v-if="visible.has( key )"
                    type="button"
                    :aria-label="'Select ' + paper.id + ' ' + other.code + ' in the matrix'"
                    @click="emit( 'choose', key )"
                >
                    {{ paper.id }} {{ other.code }}
                </button>
                <span v-else class="outside">
                    {{ paper.id }} {{ other.code }}
                    <small>Filtered out</small>
                </span>
                <a class="passage" :href="pathReaderHref( row, other )" @click="emit( 'open', $event )">
                    {{ label }}
                    <span aria-hidden="true">→</span>
                </a>
                <span class="target-title" v-html="partnerTitle( other )"></span>
            </div>
        </section>
        <section v-if="groups.size" aria-labelledby="linked-results-heading">
            <h4 id="linked-results-heading">Cross-paper links</h4>
            <p class="basis">
                Each link names results in both papers.
                <a
                    v-if="hiddenPartners"
                    :href="matrixHref( row, { linkedOnly: true }, declaration )"
                    @click="emit( 'open', $event )"
                >
                    Show all linked results
                </a>
            </p>
            <div v-for="[ id, targets ] in groups" :key="id" class="named-group">
                <a
                    class="pair"
                    :href="galaxyHref( 'pin', paper.id, id )"
                    @click="emit( 'open', $event )"
                >
                    Pin {{ paper.id }} and {{ id }} in Galaxy
                    <span aria-hidden="true">→</span>
                </a>
                <div v-for="{ key, other, links } in targets" :key="key" class="named-result">
                    <button
                        v-if="visible.has( key )"
                        type="button"
                        :aria-label="'Select ' + id + ' ' + other.code + ' in the matrix'"
                        :title="textTitle( other.claim.title )"
                        @click="emit( 'choose', key )"
                    >
                        {{ id }} {{ other.code }}
                    </button>
                    <span v-else class="outside">
                        {{ id }} {{ other.code }}
                        <small>Filtered out</small>
                    </span>
                    <div class="partner-actions">
                        <a
                            :href="galaxyResultHref( 'linked', row, other )"
                            :aria-label="'Show the link to ' + id + ' ' + other.code + ' in Galaxy'"
                            @click="emit( 'open', $event )"
                        >
                            Galaxy
                        </a>
                        <a
                            :href="comparisonHref( row, other )"
                            :aria-label="'Compare with ' + id + ' ' + other.code"
                            @click="emit( 'open', $event )"
                        >
                            Compare
                        </a>
                    </div>
                    <span class="target-title" v-html="partnerTitle( other )"></span>
                    <div class="source-list">
                        <a
                            v-for="link in links"
                            :key="link.id"
                            :href="linkHref( link.id )"
                            @click="emit( 'open', $event )"
                        >
                            {{ relationTypes[ link.type ].label }}
                        </a>
                    </div>
                </div>
            </div>
        </section>
    </section>
</template>

<style scoped>
#matrix-detail {
    border: 1px solid #c9d8d2;
    border-top: 3px solid var(--green);
    border-radius: 8px;
    padding: 16px 18px;
    min-width: 0;
    overflow-wrap: anywhere;
    background: #fff;
    font-size: 14px;
    line-height: 1.5;
}
#matrix-detail:not(.inline) {
    position: sticky;
    top: var(--matrix-top);
    max-height: calc(100dvh - var(--matrix-top) - 12px);
    overflow-y: auto;
    scrollbar-width: thin;
    scrollbar-gutter: stable;
}
.inline {
    margin: 2px 0 14px;
}
/* On narrow screens the detail shares a scroll area with the column headings. */
.inline :deep(:is(a, button, summary, [tabindex])) {
    scroll-margin-block: calc(var(--matrix-top) + 50px) 12px;
}
header,
.confidence-line,
.source-list {
    display: flex;
    align-items: center;
    flex-wrap: wrap;
    gap: 4px 10px;
    color: var(--muted);
    font-size: 13px;
}
header .result-address,
.named-result button,
.outside {
    font:
        650 13px ui-monospace,
        monospace;
    color: var(--green);
}
header button {
    margin-left: auto;
    padding: 6px 9px;
    color: var(--green);
}
header .result-address {
    margin: 0;
    padding: 4px 7px;
    background: #eef6f1;
    border: 1px solid #c8ded2;
}
header .result-address:hover {
    text-decoration: underline;
}
h3 {
    margin: 9px 0 6px;
    font:
        500 21px/1.24 Georgia,
        serif;
    color: #1d382f;
}
.source-paper {
    font-size: 13px;
}
.confidence-line {
    margin: 14px 0 4px;
}
.confidence-line strong {
    display: inline-flex;
    align-items: center;
    gap: 7px;
    color: var(--atlas-ink);
}
.confidence-line strong::before {
    content: '';
    width: 13px;
    height: 12px;
    background: var(--cell);
    border: 1px solid #abbdb2;
    border-radius: 3px;
}
.matrix-actions {
    display: grid;
    grid-template-columns: 1fr 1fr;
    gap: 7px;
    margin: 14px 0;
}
.matrix-actions a,
.matrix-actions > button,
.matrix-actions :deep(.save-to-packet) {
    min-height: 38px;
    font-size: 14px;
    line-height: 1.25;
    padding: 6px;
    display: flex;
    align-items: center;
    justify-content: center;
    gap: 6px;
    text-decoration: none;
    border-radius: 5px;
    border: 1px solid #c6d6cd;
    color: var(--green);
}
.matrix-actions svg {
    width: 18px;
    height: 18px;
    stroke: currentColor;
    stroke-width: 1.5;
    fill: none;
}
.matrix-actions :deep(.save-to-packet) {
    width: 100%;
    height: 100%;
}
.matrix-actions a:hover {
    background: #eff5f2;
}
.matrix-actions a.read-result,
.matrix-actions > button[aria-pressed='true'] {
    color: white;
    background: var(--green);
    border-color: var(--green);
}
.matrix-actions .read-result:hover {
    background: #1b4234;
}
.scope {
    margin: 0 0 8px;
}
.matrix-review {
    --star-edge: var(--line);
    --star-ink: var(--green);
    --star-muted: var(--atlas-muted);
    margin: 12px 0;
    border-bottom: 1px solid var(--line);
}
.matrix-review :deep(summary) {
    cursor: pointer;
    color: var(--green);
    font-weight: 600;
}
.matrix-review :deep(.proposed) {
    border-left: 3px solid #80b59a;
    padding-inline: 10px;
    background: #f1f7f4;
}
.matrix-review :deep(h4) {
    font-size: 14px;
    margin: 10px 0 4px;
}
.matrix-review :deep(p) {
    margin: 0 0 10px;
}
.trace-results {
    display: inline-block;
    padding: 5px 0;
    font-size: 13px;
    font-weight: 600;
}
.system-link,
.locator,
.basis,
.qualification {
    margin: 4px 0;
    color: var(--atlas-muted);
    font-size: 13px;
}
#matrix-detail > section {
    margin-top: 16px;
    padding-top: 12px;
    border-top: 1px solid var(--line);
}
h4 {
    font-size: 16px;
    margin: 0;
}
.pair,
.named-result {
    display: grid;
    grid-template-columns: minmax(0, 1fr) auto;
    align-items: center;
    gap: 5px;
    margin-top: 9px;
}
.pair {
    background: #f0f6f3;
    border-radius: 4px;
    font-weight: 600;
    font-size: 13px;
    padding: 7px 10px;
    text-decoration: none;
}
.pair:hover {
    text-decoration: underline;
}
.named-result {
    font-size: 13px;
}
.named-result + .named-result {
    border-top: 1px solid var(--line);
    padding-top: 8px;
}
.named-result button {
    justify-self: start;
    border-color: #bbcec6;
    padding: 7px 9px;
}
.partner-actions {
    display: flex;
    gap: 14px;
}
.partner-actions a {
    padding-block: 6px;
}
.text-peer {
    grid-template-columns: minmax(65px, auto) minmax(0, 1fr);
}
.text-peer button {
    border-color: #7fabc6;
}
.passage {
    padding-block: 6px;
    text-align: right;
    color: #18577e;
}
.outside {
    display: flex;
    flex-wrap: wrap;
    gap: 2px 8px;
}
.outside small {
    font:
        12px system-ui,
        sans-serif;
    color: var(--muted);
}
.target-title,
.source-list {
    grid-column: 1 / -1;
}
.source-list a {
    min-height: 24px;
}
@media (max-width: 420px) {
    #matrix-detail {
        padding: 12px;
    }
}
</style>
