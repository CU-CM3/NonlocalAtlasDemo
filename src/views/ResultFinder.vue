<script setup>
import { computed, inject, ref, shallowRef, watch } from 'vue';
import { packetKey } from '../packet-selection.js';
import SaveResult from '../components/SaveResult.vue';
import { confidenceExplanations, confidenceLabels } from '../contributions.js';
import { downloadJson } from '../download.js';
import SearchLink from '../components/SearchLink.vue';
import MatchEvidence from '../components/MatchEvidence.vue';
import { describeResultFilters, emptyFilters, searchHref } from '../search-location.js';
import { rich } from '../reading.js';
import { comparisonHref } from '../router/index.js';
import { exportResults, resultHref } from '../result-search.js';

const { data, rows, matches, papers } = defineProps( {
    data: Object,
    rows: Array,
    matches: Array,
    papers: Number,
} );
const emit = defineEmits( [ 'open' ] );
const packet = inject( packetKey );
const input = ref( null );
const statuses = computed( () =>
    Object.keys( confidenceLabels ).filter(
        ( status ) => status === filters.value.status || rows.some( ( row ) => row.status === status ),
    ),
);
const hasExternal = rows.some( ( row ) => row.external.length );
const filters = defineModel( 'filters', { type: Object, default: () => ( { ...emptyFilters } ) } );
const href = computed( () => searchHref( 'results', filters.value ) );
const batch = 12;
const limit = ref( batch );
const first = shallowRef( null );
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
    },
    { deep: true },
);

function focusSearch() {
    input.value.focus();
    input.value.select();
}
defineExpose( { focusSearch } );

function reset() {
    filters.value = { ...emptyFilters };
    focusSearch();
}

function download() {
    downloadJson( 'atlas-results.json', exportResults( matches, filters.value, location.href ) );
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
        class="discovery-panel result-finder"
        :class="{ comparing: first }"
        id="result-finder"
        aria-labelledby="finder-title"
    >
        <header class="workflow-intro">
            <h1 id="finder-title">Find results</h1>
            <p>
                Search {{ rows.length }} results across {{ data.papers.length }} papers on the map.
                Open a result to inspect its sources. Compare two results or save several in a
                research packet.
            </p>
        </header>
        <form
            role="search"
            aria-label="Search results on the map"
            @submit.prevent
            @reset.prevent="reset"
        >
            <div class="filters">
                <label>
                    Search within results
                    <input
                        ref="input"
                        type="search"
                        v-model="filters.query"
                        placeholder="Theorem, assumption, or DOI"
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
            </div>
            <div class="filter-actions">
                <label v-if="hasExternal || filters.checkedOnly" class="checks-filter">
                    <input type="checkbox" v-model="filters.checkedOnly" />
                    Papers with external checks
                </label>
                <button type="reset">Clear filters</button>
            </div>
            <p v-if="filters.status" class="level-description" role="status">
                {{ confidenceExplanations[ filters.status ] }}
            </p>
        </form>
        <aside v-if="first" class="selection" aria-label="Result comparison">
            <div role="status">
                <strong>Select Compare on another result</strong>
                <span :title="first.claim.title">
                    {{ first.claim.id }} · {{ first.claim.title }}
                </span>
            </div>
            <button type="button" @click="focusSearch">Search again</button>
            <button type="button" @click="cancelComparison">Cancel</button>
        </aside>
        <header class="match-header">
            <div class="match-total">
                <h2 aria-live="polite">
                    {{ matches.length }} {{ matches.length === 1 ? 'result' : 'results' }} in
                    {{ papers }} {{ papers === 1 ? 'paper' : 'papers' }}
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
        <p v-if="!matches.length">
            No results match these filters. Try fewer terms or clear the filters.
        </p>
        <article
            v-for="row in matches.slice( 0, limit )"
            :key="row.section + row.claim.id"
            class="match"
            :data-selected="selected( row )"
        >
            <div class="metadata">
                <span>{{ row.paper.shortTitle }} · {{ row.paper.year }}</span>
                <span>
                    {{ row.section === 'theory' ? 'Theory' : 'Numerical' }}
                    <template v-if="row.claim.number && row.claim.number !== 'Contribution'">
                        · {{ row.claim.number }}
                    </template>
                </span>
                <span class="confidence" :data-status="row.status">
                    {{ confidenceLabels[ row.status ] }}
                </span>
                <button
                    type="button"
                    class="compare"
                    :aria-pressed="selected( row )"
                    :aria-label="
                        ( selected( row ) ? 'Remove from comparison' : 'Compare' ) +
                        ' · ' +
                        row.claim.title
                    "
                    @click="compare( row, $event )"
                >
                    {{ selected( row ) ? 'Remove' : 'Compare' }}
                </button>
                <SaveResult :row="row" compact />
            </div>
            <h3>
                <a :href="resultHref( row )" @click="open" v-html="rich( row.claim.title )"></a>
            </h3>
            <p v-html="rich( row.claim.scope )"></p>
            <MatchEvidence :row="row" />
        </article>
        <button v-if="matches.length > limit" type="button" class="more" @click="limit += batch">
            Show {{ Math.min( batch, matches.length - limit ) }} more
        </button>
    </section>
</template>

<style scoped>
.result-finder {
    padding-bottom: 60px;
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
    margin-top: 0;
}
.filters {
    display: grid;
    grid-template-columns: minmax(0, 1fr) auto auto;
    gap: 14px;
}
.filters label {
    min-width: 0;
    margin: 0;
}
.filters input,
select {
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
    padding: 20px 0;
    border-bottom: 1px solid var(--line);
    overflow-wrap: anywhere;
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
@media (max-width: 840px) {
    .filters {
        grid-template-columns: 2fr 3fr;
        gap: 10px;
    }
    .filters label:first-child {
        grid-column: 1 / -1;
    }
    .filters input,
    select {
        font-size: 16px;
    }
    .confidence {
        margin-left: 0;
    }
    .compare {
        margin-left: auto;
        min-height: 38px;
    }
}
@media (max-width: 450px) {
    .filters {
        grid-template-columns: 1fr;
    }
}
</style>
