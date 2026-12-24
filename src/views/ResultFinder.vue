<script setup>
import { computed, inject, nextTick, ref, shallowRef, watch } from 'vue';
import { ResultMatrix } from '../async-views.js';
import {
    declarationKind,
    kernelHref,
    matchDeclaration,
    resultDeclaration,
    targetProof,
} from '../kernel.js';
import { marks, numericalMark } from '../verification.js';
import { packetKey } from '../packet-selection.js';
import SaveResult from '../components/SaveResult.vue';
import { confidenceExplanations, confidenceLabels } from '../contributions.js';
import { downloadJson } from '../download.js';
import SearchLink from '../components/SearchLink.vue';
import MatchEvidence from '../components/MatchEvidence.vue';
import {
    connectionChoice,
    connectionFilters,
    connectionLabels,
    describeResultFilters,
    emptyFilters,
    resultKey,
    searchHref,
    theoremMatrixHref,
} from '../search-location.js';
import { rich, textTitle } from '../reading.js';
import { comparisonHref, pathReaderHref } from '../router/index.js';
import { exportResults, resultHref } from '../result-search.js';

const { data, rows, matches, papers } = defineProps( {
    data: Object,
    index: Object,
    rows: Array,
    matches: Array,
    papers: Number,
} );
const emit = defineEmits( [ 'open' ] );
const packet = inject( packetKey );
const root = ref( null );
const input = ref( null );
const total = ref( null );
const grid = ref( null );
const pathEntry = computed( () => {
    if ( grid.value?.pathEntry ) return grid.value.pathEntry;
    const row = matches.length === 1 && matches[ 0 ];
    if ( row?.hasPath ) return { href: pathReaderHref( row ), label: row.paper.id + ' ' + row.code };
} );
const pathLabel = computed( () =>
    pathEntry.value ? 'Explore result paths from ' + pathEntry.value.label : 'Explore result paths',
);
const matrix = defineModel( 'matrix', { type: Object } );
const statuses = computed( () =>
    Object.keys( confidenceLabels ).filter(
        ( status ) =>
            status === filters.value.status ||
            rows.some(
                ( row ) =>
                    row.status === status &&
                    ( !filters.value.section || row.section === filters.value.section ),
            ),
    ),
);
const hasExternal = rows.some( ( row ) => row.external.length );
const filters = defineModel( 'filters', { type: Object, default: () => ( { ...emptyFilters } ) } );
const theoryGrid = computed( () => matrix.value && filters.value.section === 'theory' );
const connection = computed( {
    get: () => connectionChoice( filters.value ),
    set( choice ) {
        const { linkedOnly, connection, ...other } = filters.value;
        filters.value = { ...other, ...connectionFilters( choice ) };
    },
} );
const connectionHelp = {
    path: 'Each result has a text mention or a cross-paper link.',
    mention:
        'The Atlas text for one result names another in the same paper. Either result can match.',
    cross: 'Each result shares a source record with a result in another paper.',
    none: 'These result versions have no recorded path. Their papers can still be related.',
};
const href = computed( () => searchHref( 'results', filters.value, matrix.value ) );
const batch = 12;
const limit = ref( batch );
let listed = '';
const first = shallowRef( null );
function matchedKind( row ) {
    const proof = targetProof( data.kernel, row.claim.id );
    return declarationKind( proof, matchDeclaration( proof, filters.value.query ) );
}
function selected( row ) {
    return first.value?.claim.id === row.claim.id && first.value.section === row.section;
}

function compare( row, event ) {
    if ( !first.value || selected( row ) ) {
        first.value = first.value ? null : row;
        return;
    }
    emit( 'open', comparisonHref( first.value, row ), event.currentTarget );
}

function cancelComparison() {
    first.value = null;
    focusSearch();
}

watch(
    filters,
    () => {
        limit.value = batch;
        listed = '';
    },
    { deep: true },
);

function focusSearch() {
    input.value.focus( { preventScroll: true } );
    input.value.select();
    input.value.scrollIntoView( { block: 'center' } );
}
// Direct matrix links should show cells on small screens without opening the keyboard.
function revealMatrix() {
    if ( document.activeElement !== total.value ) return;
    const tile = root.value.querySelector( '.result-tile' );
    if ( tile && tile.getBoundingClientRect().bottom > window.innerHeight - 48 )
        total.value.scrollIntoView( { block: 'start' } );
}
function focusView() {
    if ( !matrix.value || !matches.length ) return focusSearch();
    if ( matrix.value.focus ) return grid.value?.reveal?.();
    if ( !filters.value.area && href.value !== theoremMatrixHref ) return focusSearch();
    total.value.focus( { preventScroll: true } );
    revealMatrix();
}
defineExpose( { focusSearch, focusView } );

async function changeView( showMatrix, focus = listed ) {
    if ( showMatrix === !!matrix.value ) return;
    if ( showMatrix ) {
        matrix.value = { focus };
        return;
    }
    // A result near the end of the matrix can be past the first list page.
    listed = matrix.value.focus;
    matrix.value = null;
    const position = matches.findIndex( ( row ) => resultKey( row ) === listed );
    if ( position < 0 ) {
        listed = '';
        return;
    }
    limit.value = Math.max( limit.value, Math.ceil( ( position + 1 ) / batch ) * batch );
    await nextTick();
    const code = root.value?.querySelectorAll( '.match .result-code' )[ position ];
    code?.focus( { preventScroll: true } );
    code?.scrollIntoView( { block: 'center' } );
}

async function filterChanged() {
    await nextTick();
    if ( matrix.value?.focus && !matches.some( ( row ) => resultKey( row ) === matrix.value.focus ) )
        matrix.value = { focus: '' };
}

function setArea( area ) {
    if ( area ) filters.value.area = area;
    else delete filters.value.area;
}

function reset() {
    filters.value = { ...emptyFilters };
    focusSearch();
}

function download() {
    downloadJson(
        'atlas-results.json',
        exportResults( matches, filters.value, location.href, matrix.value ),
    );
}

function selectMatches( event ) {
    packet.show( event.currentTarget, {
        search: describeResultFilters( filters.value ),
        ...packet.previewMatches( matches ),
    } );
}

function open( event ) {
    if ( event.ctrlKey || event.metaKey || event.altKey || event.shiftKey ) return;
    event.preventDefault();
    emit( 'open', event.currentTarget.hash, event.currentTarget );
}
</script>

<template>
    <section
        ref="root"
        class="discovery-panel result-finder"
        :class="{ comparing: first, 'matrix-mode': matrix }"
        id="result-finder"
        aria-labelledby="finder-title"
    >
        <header class="workflow-intro">
            <div class="finder-heading">
                <h1 id="finder-title">
                    {{ theoryGrid ? 'Theorem matrix' : 'Find results' }}
                </h1>
                <a
                    class="path-reader-link"
                    :href="pathEntry?.href || '#paths'"
                    :aria-label="pathLabel"
                    :title="pathLabel + ' in the full Atlas'"
                    @click="open"
                >
                    <svg viewBox="0 0 24 24" aria-hidden="true">
                        <circle cx="4" cy="12" r="2.5" />
                        <circle cx="19" cy="5" r="2.5" />
                        <circle cx="19" cy="19" r="2.5" />
                        <path d="M7 12 C13 12 10 5 16 5 M7 12 C13 12 10 19 16 19" />
                    </svg>
                    <span>Result paths</span>
                </a>
                <div class="result-views" role="group" aria-label="Result view">
                    <button type="button" :aria-pressed="!matrix" @click="changeView( false )">
                        <svg viewBox="0 0 20 20" aria-hidden="true">
                            <path d="M2 4h2m3 0h11M2 10h2m3 0h11M2 16h2m3 0h11" />
                        </svg>
                        List
                    </button>
                    <button type="button" :aria-pressed="!!matrix" @click="changeView( true )">
                        <svg viewBox="0 0 20 20" aria-hidden="true">
                            <path d="M2 2h6v6H2zM12 2h6v6h-6zM2 12h6v6H2zM12 12h6v6h-6z" />
                        </svg>
                        Matrix
                    </button>
                </div>
            </div>
            <p v-if="theoryGrid">
                Select a theorem or another theory result to read its review, evidence and any
                proposed correction.
            </p>
            <p v-else>
                Search {{ rows.length }} results across {{ data.papers.length }} papers.
                <template v-if="matrix">
                    Select a cell to inspect its sources or compare results.
                </template>
                <template v-else>Select a result code to locate it in the matrix.</template>
            </p>
        </header>
        <form
            role="search"
            aria-label="Search results on the map"
            @submit.prevent="matrix && grid?.inspect?.()"
            @input="filterChanged"
            @change="filterChanged"
            @reset.prevent="reset"
        >
            <div class="filters">
                <label>
                    Search within results
                    <input
                        ref="input"
                        type="search"
                        v-model="filters.query"
                        placeholder="Keyword, DOI, N3 or N3 T4"
                        autocomplete="off"
                    />
                </label>
                <label>
                    Section
                    <select v-model="filters.section">
                        <option value="">All sections</option>
                        <option value="theory">Theory</option>
                        <option value="numerical">Numerical</option>
                    </select>
                </label>
                <label>
                    Atlas confidence
                    <select v-model="filters.status">
                        <option value="">All levels</option>
                        <option v-for="status in statuses" :key="status" :value="status">
                            {{ confidenceLabels[ status ] }}
                        </option>
                    </select>
                </label>
                <label>
                    Research area
                    <select
                        class="area-filter"
                        :title="filters.area || 'Research area'"
                        :value="filters.area || ''"
                        @change="setArea( $event.target.value )"
                    >
                        <option value="">All research areas</option>
                        <option
                            v-if="filters.area && !index.tones.has( filters.area )"
                            :value="filters.area"
                        >
                            Unknown area
                        </option>
                        <option v-for="name in index.tones.keys()" :key="name" :value="name">
                            {{ name }}
                        </option>
                    </select>
                </label>
            </div>
            <div class="filter-actions">
                <label class="connection-filter">
                    Connection
                    <select
                        v-model="connection"
                        :aria-describedby="connection ? 'connection-help' : undefined"
                    >
                        <option value="">All results</option>
                        <option v-for="( label, name ) in connectionLabels" :key="name" :value="name">
                            {{ label }}
                        </option>
                    </select>
                </label>
                <label v-if="hasExternal || filters.checkedOnly" class="checks-filter">
                    <input type="checkbox" v-model="filters.checkedOnly" />
                    Papers with external checks
                </label>
                <label
                    v-if="( data.kernel && filters.section !== 'numerical' ) || filters.leanOnly"
                    class="checks-filter"
                >
                    <input type="checkbox" v-model="filters.leanOnly" />
                    With Lean evidence
                </label>
                <a v-if="data.kernel" :href="kernelHref()">Lean library ↗</a>
                <button type="reset">Clear filters</button>
            </div>
            <p v-if="connection" id="connection-help" class="level-description">
                {{ connectionHelp[ connection ] }}
            </p>
            <p v-if="filters.status" class="level-description" role="status">
                <strong>{{ confidenceLabels[ filters.status ] }}</strong>
                {{ confidenceExplanations[ filters.status ] }}
                <template v-if="filters.status === 'lean' && filters.section === 'numerical'">
                    Choose “All levels” to view numerical results.
                </template>
                <template v-else-if="filters.status === 'lean'">
                    For partial steps and other checked declarations, clear the confidence filter
                    and select “With Lean evidence”.
                </template>
            </p>
        </form>
        <div v-if="first" class="selection" role="group" aria-label="Result comparison">
            <div role="status">
                <strong>Select Compare on another result</strong>
                <span :title="textTitle( first.claim.title )">
                    {{ first.paper.id }} {{ first.code }} · {{ textTitle( first.claim.title ) }}
                </span>
            </div>
            <button type="button" @click="focusSearch">Search again</button>
            <button type="button" @click="cancelComparison">Cancel</button>
        </div>
        <header class="match-header">
            <div class="match-total">
                <h2 ref="total" tabindex="-1" aria-live="polite">
                    <template v-if="filters.leanOnly && !data.kernel">
                        Lean index unavailable
                    </template>
                    <template v-else>
                        {{ matches.length }} {{ matches.length === 1 ? 'result' : 'results' }} in
                        {{ papers }} {{ papers === 1 ? 'paper' : 'papers' }}
                    </template>
                </h2>
                <button
                    v-if="matches.length"
                    type="button"
                    class="select-matches"
                    aria-haspopup="dialog"
                    aria-controls="packet-dialog"
                    @click="selectMatches"
                >
                    Select for packet
                </button>
            </div>
            <div class="search-actions">
                <button
                    type="button"
                    :class="packet.saved.value.length ? 'view-packet' : 'open-packet'"
                    aria-haspopup="dialog"
                    aria-controls="packet-dialog"
                    @click="packet.show( $event.currentTarget )"
                >
                    <template v-if="packet.saved.value.length">
                        Research packet ({{ packet.saved.value.length }})
                    </template>
                    <template v-else>Open packet</template>
                </button>
                <a
                    v-if="matches.length"
                    class="show-on-map"
                    :href="searchHref( 'resultMap', filters )"
                    @click="open"
                >
                    Show on map
                </a>
                <SearchLink :href="href" />
                <button type="button" :disabled="!matches.length" @click="download">
                    Export results
                </button>
            </div>
        </header>
        <p v-if="filters.leanOnly && !data.kernel" role="alert">
            Reload the page or clear “With Lean evidence” to search without the Lean index.
        </p>
        <p v-else-if="filters.leanOnly && filters.section === 'numerical'">
            Lean checks apply to theory. Clear “With Lean evidence” to view numerical results.
        </p>
        <p v-else-if="!matches.length">
            No results match these filters. Try fewer terms or clear the filters.
        </p>
        <ResultMatrix
            v-else-if="matrix"
            ref="grid"
            :rows="rows"
            :matches="matches"
            :index="index"
            :focus="matrix.focus"
            :proof="matrix.proof"
            :query="filters.query"
            :first="first"
            @vue:mounted="revealMatrix"
            @choose="matrix = { focus: $event }"
            @proof="matrix = $event"
            @search="focusSearch"
            @compare="compare"
            @open="open"
        />
        <template v-else>
            <article
                v-for="row in matches.slice( 0, limit )"
                :key="row.section + row.claim.id"
                class="match"
                :data-selected="selected( row )"
            >
                <div class="metadata">
                    <span class="paper-name">
                        <button
                            type="button"
                            class="result-code"
                            title="Show in the result matrix"
                            :aria-label="
                                'Show ' + row.paper.id + ' ' + row.code + ' in the result matrix'
                            "
                            @click="changeView( true, resultKey( row ) )"
                        >
                            <svg viewBox="0 0 20 20" aria-hidden="true">
                                <path d="M2 2h6v6H2zM12 2h6v6h-6zM2 12h6v6H2zM12 12h6v6h-6z" />
                            </svg>
                            {{ row.paper.id }} {{ row.code }}
                        </button>
                        <span>{{ row.paper.shortTitle }} · {{ row.paper.year }}</span>
                    </span>
                    <span>
                        {{ row.section === 'theory' ? 'Theory' : 'Numerical' }}
                        <template v-if="row.numbering.caption">
                            · {{ row.numbering.caption }}
                        </template>
                    </span>
                    <span class="confidence" :data-status="row.status">
                        {{ confidenceLabels[ row.status ] }}
                    </span>
                </div>
                <div class="match-copy">
                    <h3>
                        <a
                            :href="resultHref( row, resultDeclaration( row, filters.query ) )"
                            @click="open"
                            v-html="rich( row.claim.title )"
                        ></a>
                    </h3>
                    <p v-html="rich( row.claim.scope )"></p>
                </div>
                <div class="match-actions">
                    <a
                        v-if="numericalMark( row )"
                        class="check-tag"
                        :data-check="numericalMark( row )"
                        :href="resultHref( row )"
                        @click="open"
                    >
                        {{ marks[ numericalMark( row ) ].label }}
                    </a>
                    <a
                        v-if="row.section === 'theory' && targetProof( data.kernel, row.claim.id )"
                        class="lean-result check-tag"
                        :data-check="matchedKind( row )"
                        :href="
                            kernelHref(
                                row.claim.id,
                                matchDeclaration(
                                    targetProof( data.kernel, row.claim.id ),
                                    filters.query,
                                ),
                            )
                        "
                    >
                        {{ marks[ matchedKind( row ) ].label }}
                    </a>
                    <button
                        type="button"
                        class="compare"
                        :aria-pressed="selected( row )"
                        :aria-label="
                            ( selected( row ) ? 'Remove from comparison' : 'Compare' ) +
                            ' · ' +
                            textTitle( row.claim.title )
                        "
                        @click="compare( row, $event )"
                    >
                        {{ selected( row ) ? 'Remove' : 'Compare' }}
                    </button>
                    <SaveResult :row="row" compact />
                    <a
                        v-if="row.hasPath"
                        class="match-path"
                        :href="pathReaderHref( row )"
                        :aria-label="'Explore paths from ' + row.paper.id + ' ' + row.code"
                        title="Follow recorded connections in the full Atlas"
                        @click="open"
                    >
                        Paths →
                    </a>
                </div>
                <MatchEvidence :row="row" />
            </article>
            <button
                v-if="matches.length > limit"
                type="button"
                class="more"
                @click="limit += batch"
            >
                Show {{ Math.min( batch, matches.length - limit ) }} more
            </button>
        </template>
    </section>
</template>

<style scoped>
.result-finder {
    padding-bottom: 60px;
}
.result-finder.matrix-mode {
    max-width: 1520px;
    overflow: visible;
}
.finder-heading,
.result-views,
.result-views button {
    display: flex;
    align-items: center;
    gap: 7px;
}
.finder-heading {
    justify-content: space-between;
    flex-wrap: wrap;
    margin-bottom: 5px;
}
.finder-heading h1 {
    margin: 0;
}
.path-reader-link {
    display: inline-flex;
    align-items: center;
    gap: 7px;
    margin-left: auto;
    font-size: 14px;
    font-weight: 600;
    min-height: 40px;
    padding: 4px 10px;
    text-decoration: none;
}
.path-reader-link:hover {
    text-decoration: underline;
}
.path-reader-link svg {
    width: 20px;
    height: 20px;
    fill: none;
    stroke: currentColor;
    stroke-width: 1.7;
}
.result-views {
    padding: 3px;
    gap: 2px;
    border: 1px solid var(--line);
    border-radius: 8px;
}
.result-views button {
    border: 0;
    min-height: 36px;
    color: var(--green);
    padding: 4px 12px;
    font-weight: 600;
}
.result-views button[aria-pressed='true'] {
    background: var(--green);
    color: #fff;
}
.result-views svg,
.result-code svg {
    width: 16px;
    height: 16px;
    stroke: currentColor;
    stroke-width: 1.6;
    fill: none;
}
.result-code {
    display: inline-flex;
    align-items: center;
    vertical-align: middle;
    white-space: nowrap;
    min-height: 32px;
    padding: 4px 8px;
    gap: 6px;
    border-color: #bfd3c9;
    background: #f3f9f6;
    font:
        650 12px ui-monospace,
        monospace;
    color: var(--green);
    margin-right: 6px;
}
.result-code svg {
    width: 13px;
    height: 13px;
}
.result-code:is(:hover, :focus) {
    background: var(--green);
    color: #fff;
}
.result-finder.comparing {
    overflow: visible;
}
.comparing :is(a, button, summary, input, select) {
    scroll-margin-top: 145px;
}
.selection {
    position: sticky;
    top: 0;
    margin-bottom: 16px;
    display: flex;
    align-items: center;
    flex-wrap: wrap;
    gap: 8px;
    padding: 12px 16px;
    background: #f3f9f6;
    color: var(--green);
    border: 1px solid #aac7b9;
    border-radius: 10px;
    z-index: 2;
    font-size: 14px;
    line-height: 1.5;
}
.selection div {
    flex: 1 1 230px;
    min-width: 0;
}
.selection span {
    display: block;
    color: var(--muted);
    overflow: hidden;
    white-space: nowrap;
    text-overflow: ellipsis;
}
.compare {
    color: var(--green);
    font-size: 13px;
    padding: 5px 10px;
    line-height: 1.5;
    border-color: #bfd3c9;
}
.compare[aria-pressed='true'] {
    background: var(--green);
    color: white;
}
.view-packet {
    color: var(--green);
    border-color: #aac7b9;
    background: #f3f9f6;
}
.match[data-selected='true'] {
    border-left: 3px solid var(--green);
    padding-left: 14px;
}
.workflow-intro p {
    margin: 0 0 14px;
}
.filters {
    display: grid;
    grid-template-columns: minmax(0, 1fr) auto auto auto;
    gap: 14px;
}
.filters label {
    min-width: 0;
    margin: 0;
}
.filters input,
.filters select {
    display: block;
    width: 100%;
    margin-top: 5px;
    background-color: white;
    color: inherit;
    font:
        400 15px/1.4 system-ui,
        sans-serif;
    height: 44px;
    border: 1px solid #bdcdc3;
    border-radius: 6px;
    padding: 8px 12px;
}
.filter-actions,
.match-header,
.metadata,
.match-actions,
.confidence {
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    gap: 5px 14px;
}
.filter-actions {
    margin: 8px 0 18px;
}
.filter-actions label {
    margin: 0;
}
.connection-filter {
    display: flex;
    align-items: center;
    gap: 8px;
    font-size: 14px;
}
.connection-filter select {
    height: 38px;
    background-color: white;
    border: 1px solid #bdcdc3;
    border-radius: 6px;
    color: var(--atlas-ink);
    font:
        400 14px system-ui,
        sans-serif;
    padding-inline: 8px 20px;
}
.filters select {
    text-overflow: ellipsis;
}
.filter-actions button {
    padding-inline: 0;
    margin-left: auto;
    border: none;
    color: var(--green);
}
.level-description {
    margin: -6px 0 18px;
    font-size: 14px;
    color: var(--muted);
}
.match-header {
    justify-content: space-between;
    border-bottom: 1px solid var(--line);
    padding-bottom: 10px;
}
.match-header h2 {
    margin: 0;
    scroll-margin-top: 12px;
    color: var(--green);
    font-size: 16px;
}
.match-total {
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    gap: 2px 14px;
}
.select-matches {
    padding-inline: 0;
    border: none;
    color: var(--green);
    text-decoration: underline;
    text-underline-offset: 3px;
    min-height: 38px;
}
.show-on-map {
    padding: 9px 12px;
    border-radius: 5px;
    background: var(--green);
    color: white;
    font-size: 14px;
    text-decoration: none;
}
.show-on-map:hover {
    background: #193f32;
}
button {
    font-size: 14px;
}
.match {
    display: grid;
    grid-template-columns: minmax(0, 1fr) auto;
    column-gap: 14px;
    padding: 20px 0;
    border-bottom: 1px solid var(--line);
    overflow-wrap: anywhere;
}
.match-actions {
    grid-column: 2;
    grid-row: 1;
}
.match-path {
    display: inline-flex;
    align-items: center;
    min-height: 36px;
    font-size: 14px;
    font-weight: 600;
    text-underline-offset: 3px;
    white-space: nowrap;
}
.match-copy,
.match-evidence {
    grid-column: 1 / -1;
    min-width: 0;
}
.paper-name {
    display: flex;
    align-items: center;
    gap: 4px;
}
.metadata {
    font-size: 13px;
    color: var(--muted);
}
.confidence {
    gap: 7px;
    margin-left: auto;
}
.confidence::before {
    content: '';
    width: 13px;
    height: 11px;
    border: 1px solid #aab9b3;
    border-radius: 3px;
    background: var(--cell);
}
.match h3 {
    margin: 5px 0;
    font:
        500 clamp(19px, 2vw, 22px) / 1.3 Georgia,
        serif;
}
.match h3 a {
    text-decoration: none;
}
.match h3 a:hover {
    text-decoration: underline;
}
.match p {
    margin: 0;
    font-size: 15px;
    line-height: 1.55;
}
.more {
    display: block;
    margin: 20px auto;
}
@media (max-width: 1000px) {
    .filters {
        grid-template-columns: auto auto minmax(0, 1fr);
        gap: 10px;
    }
    .filters label:first-child {
        grid-column: 1 / -1;
    }
    .filters input,
    .filters select {
        font-size: 16px;
    }
}
@media (max-width: 840px) {
    .confidence {
        margin-left: 0;
    }
    .match {
        display: block;
    }
    .match-actions {
        margin-top: 10px;
        gap: 8px;
    }
    .compare {
        min-height: 38px;
    }
}
@media (max-width: 740px) {
    .filters {
        grid-template-columns: minmax(122px, 2fr) minmax(0, 3fr);
        column-gap: 8px;
    }
    .filters label:last-child {
        grid-column: 1 / -1;
    }
}
@media (max-width: 510px) {
    .path-reader-link span {
        display: none;
    }
    .path-reader-link {
        padding-inline: 7px;
    }
}
@media (max-width: 450px) {
    .connection-filter {
        width: 100%;
    }
    .connection-filter select {
        flex: 1;
        height: 44px;
    }
    .paper-name {
        width: 100%;
    }
    .result-views button {
        padding-inline: 8px;
    }
    .workflow-intro p {
        display: none;
    }
    .finder-heading {
        margin-bottom: 12px;
    }
    .filter-actions {
        margin: 4px 0 10px;
    }
    .match-total {
        width: 100%;
        justify-content: space-between;
        column-gap: 6px;
    }
    .search-actions {
        display: grid;
        grid-template-columns: repeat(2, minmax(0, 1fr));
        width: 100%;
        text-align: center;
    }
    .search-actions :deep(button) {
        width: 100%;
    }
    .search-actions :deep(button),
    .search-actions .show-on-map {
        padding-inline: 6px;
        min-height: 42px;
        font-size: 14px;
    }
    .search-actions :deep(.search-link:has(input, small:not(:empty))) {
        grid-column: 1 / -1;
    }
    .filters select {
        padding-inline: 8px 4px;
    }
}
@media (max-width: 360px) {
    .result-views svg {
        display: none;
    }
    .filter-actions {
        gap: 6px 12px;
    }
    .filter-actions > a {
        display: inline-flex;
        align-items: center;
        min-height: 36px;
    }
    .filter-actions label,
    .filter-actions button,
    .select-matches,
    .search-actions :deep(button),
    .search-actions .show-on-map {
        font-size: 13px;
    }
    .match-total h2 {
        font-size: 14px;
    }
}
</style>
