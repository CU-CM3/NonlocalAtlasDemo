<script setup>
import { computed, nextTick, onBeforeUnmount, onMounted, ref } from 'vue';
import { confidenceLabels } from '../contributions.js';
import { textTitle } from '../reading.js';
import { mentionsIn, resultPairs } from '../result-search.js';
import { pathFrom, readingGraph } from '../path-reader.js';
import { adjacentResult, matrixLayout, mentionPartners } from '../result-matrix.js';
import { resultKey } from '../search-location.js';
import MatrixDetail from './MatrixDetail.vue';
import VerificationKey from './VerificationKey.vue';
import { markDescription, resultMarks } from '../verification.js';
import { resultDeclaration } from '../kernel.js';

const { rows, matches, index, focus, first, query, proof } = defineProps( {
    query: String,
    rows: Array,
    matches: Array,
    index: Object,
    focus: String,
    proof: String,
    first: Object,
} );
const emit = defineEmits( [ 'choose', 'open', 'compare', 'search', 'proof' ] );
const root = ref( null );
const compact = ref( false );
const catalog = new Map( rows.map( ( row ) => [ resultKey( row ), row ] ) );
const layout = computed( () => matrixLayout( matches, index.tones ) );
const sections = computed( () =>
    Object.keys( layout.value.counts ).filter( ( key ) => layout.value.counts[ key ] ),
);
const badProof = computed(
    () => proof && !catalog.get( focus )?.lean?.declarations?.some( ( item ) => item.name === proof ),
);
const unavailable = computed( () => badProof.value || ( focus && !layout.value.cells.has( focus ) ) );
const active = computed( () =>
    badProof.value
        ? null
        : focus
          ? layout.value.cells.get( focus )
          : compact.value
            ? null
            : layout.value.lines[ 0 ]?.results[ 0 ],
);
const last = ref( '' );
const cursor = computed(
    () => active.value || layout.value.cells.get( last.value ) || layout.value.lines[ 0 ]?.results[ 0 ],
);
const peers = computed( () => new Set( active.value?.related?.map( ( row ) => row.key ) ) );
const mentions = computed( () => mentionPartners( active.value, catalog ) );
const mentionCount = computed( () => mentionsIn( matches ).length );
const linkedCount = computed( () => matches.filter( ( row ) => row.related?.length ).length );
const pairCount = computed( () => resultPairs( matches ).length );
const paths = computed( () => active.value && pathFrom( readingGraph( rows ), active.value ) );
const pathEntry = computed( () => focus && paths.value );
const requested = computed(
    () => ( badProof.value ? '' : proof ) || resultDeclaration( active.value, query ),
);
const detail = computed( () => ( {
    requested: requested.value,
    row: active.value,
    first,
    catalog,
    visible: layout.value.cells,
    paths: paths.value,
    mentions: mentions.value,
} ) );
const actions = {
    open: ( event ) => emit( 'open', event ),
    proof: ( request ) => emit( 'proof', request ),
    compare: ( row, event ) => emit( 'compare', row, event ),
    choose: ( key ) => select( key, true ),
    close: () => select( '', true ),
    reveal,
};

function label( row ) {
    const { paper, code, claim, status } = row;
    const parts = [ paper.id + ' ' + code ];
    if ( row.numbering.caption ) parts.push( row.numbering.caption );
    parts.push( textTitle( claim.title ), confidenceLabels[ status ] );
    parts.push( markDescription( row ) );
    if ( row.related?.length ) parts.push( 'Cross-paper links' );
    if ( row.mentions?.length ) parts.push( 'Text mentions' );
    return parts.join( ' · ' );
}

function reveal() {
    if ( !root.value?.getClientRects().length ) return;
    const cell = root.value.querySelector( 'button[tabindex="0"]' );
    const target = unavailable.value ? root.value.querySelector( '.matrix-notice' ) : cell;
    target?.focus( { preventScroll: true } );
    target?.scrollIntoView( { block: compact.value ? 'start' : 'center', inline: 'nearest' } );
}
function inspect() {
    if ( cursor.value && !unavailable.value ) select( resultKey( cursor.value ), true );
    else reveal();
}
async function select( key, jump = false ) {
    if ( !key ) last.value = focus;
    emit( 'choose', key );
    await nextTick();
    if ( jump && key ) return reveal();
    const cell = root.value?.querySelector( 'button[tabindex="0"]' );
    cell?.focus( { preventScroll: true } );
    cell?.scrollIntoView( { block: compact.value && key ? 'start' : 'nearest', inline: 'nearest' } );
}
function navigate( event, row ) {
    if ( event.altKey || event.shiftKey || event.isComposing ) return;
    if ( ![ 'ArrowLeft', 'ArrowRight', 'ArrowUp', 'ArrowDown', 'Home', 'End' ].includes( event.key ) )
        return;
    event.preventDefault();
    const next = adjacentResult( layout.value.lines, row, event.key, event.ctrlKey || event.metaKey );
    if ( next ) select( resultKey( next ) );
}
function closeDetail( event ) {
    if ( compact.value && focus && !event.isComposing ) {
        event.preventDefault();
        select( '', true );
    }
}
// A rotation can move the current row by several screens. Reposition only
// when the reader is using the matrix, leaving the search controls alone.
let width;
async function resize() {
    if ( width === window.innerWidth ) return;
    width = window.innerWidth;
    const current = document.activeElement;
    const cell = current.matches( '.result-tile' ) && root.value.contains( current );
    const panel = current.closest( '#matrix-detail' );
    const actions = 'a, button:not(.close-detail), summary';
    const action = panel ? [ ...panel.querySelectorAll( actions ) ].indexOf( current ) : -1;
    if ( panel && active.value && !focus ) emit( 'choose', resultKey( active.value ) );
    compact.value = matchMedia( '(max-width: 900px)' ).matches;
    await nextTick();
    if ( !root.value?.getClientRects().length ) return;
    if ( cell && document.activeElement === current ) reveal();
    else if ( panel && !current.isConnected ) {
        const replacement = root.value.querySelector( '#matrix-detail' )?.querySelectorAll( actions )[
            action
        ];
        if ( replacement ) replacement.focus();
        else reveal();
    }
}
onMounted( async () => {
    window.addEventListener( 'resize', resize );
    await resize();
    if ( focus ) reveal();
} );
onBeforeUnmount( () => window.removeEventListener( 'resize', resize ) );
defineExpose( { reveal, inspect, pathEntry } );
</script>

<template>
    <div ref="root" class="matrix" :class="{ compact, choosing: first }" @keydown.esc="closeDetail">
        <div class="matrix-key" role="group" aria-label="Atlas confidence and links">
            <span v-for="level in layout.levels" :key="level" :data-status="level">
                <i></i>
                {{ confidenceLabels[ level ] }}
                <b>{{ layout.statuses.get( level ) }}</b>
            </span>
            <span v-if="linkedCount" class="link-key">
                <b aria-hidden="true">◆</b>
                <b>{{ linkedCount }}</b>
                {{ linkedCount === 1 ? 'result' : 'results' }} in cross-paper links
            </span>
            <span
                v-if="mentionCount"
                class="mention-key"
                title="The blue border marks a text mention with the selected result."
            >
                <i></i>
                <b>{{ mentionCount }}</b>
                text {{ mentionCount === 1 ? 'mention' : 'mentions' }} in view
            </span>
            <span
                v-if="linkedCount"
                class="pair-count partner-key"
                title="The amber border marks a cross-paper link with the selected result."
            >
                <i v-if="pairCount"></i>
                <b>{{ pairCount }}</b>
                cross-paper {{ pairCount === 1 ? 'pair' : 'pairs' }} in view
            </span>
        </div>
        <VerificationKey :rows="matches" />
        <p v-if="unavailable" role="status" tabindex="-1" class="matrix-notice">
            {{
                badProof
                    ? 'This Lean declaration does not match the selected result version.'
                    : catalog.has( focus )
                      ? 'The filters hide the selected result.'
                      : 'This result version is unavailable.'
            }}
            Select another result in the matrix.
        </p>
        <div class="matrix-body">
            <div
                class="result-grid"
                :class="{ single: sections.length === 1 }"
                role="group"
                aria-label="Result matrix by research area"
                aria-describedby="matrix-movement"
            >
                <p id="matrix-movement" class="sr-only">
                    Use the arrow keys to select a result. Home and End move to the first and last
                    results of a paper. T means theory. N means numerical work.
                </p>
                <div class="columns">
                    <span class="paper-column">
                        <span>Paper</span>
                        <button type="button" title="Return to search (/)" @click="emit( 'search' )">
                            <span aria-hidden="true">↑</span>
                            Filters
                        </button>
                    </span>
                    <span v-for="section in sections" :key="section">
                        {{ section === 'theory' ? 'Theory' : 'Numerical' }}
                        <b>{{ layout.counts[ section ] }}</b>
                    </span>
                </div>
                <section
                    v-for="[ name, lines ] in layout.groups"
                    :key="name"
                    :data-tone="index.tones.get( name )"
                >
                    <h3>
                        {{ name }}
                        <small>
                            {{ lines.length }} {{ lines.length === 1 ? 'paper' : 'papers' }}
                        </small>
                    </h3>
                    <template v-for="line in lines" :key="line.paper.id">
                        <div
                            class="result-line"
                            :class="{ current: active?.paper.id === line.paper.id }"
                        >
                            <div class="paper-label" :title="line.paper.title">
                                <b>{{ line.paper.id }}</b>
                                <span>{{ line.paper.mapLabel || line.paper.shortTitle }}</span>
                                <small>{{ line.paper.year }}</small>
                            </div>
                            <div
                                v-for="section in sections"
                                :key="section"
                                class="cells"
                                :class="section"
                                role="group"
                                :aria-label="
                                    line.paper.id +
                                    ( section === 'theory' ? ' theory' : ' numerical' )
                                "
                            >
                                <span v-if="!line[ section ].length" class="blank">
                                    <span aria-hidden="true">—</span>
                                    <span class="sr-only">No matching results</span>
                                </span>
                                <button
                                    v-for="row in line[ section ]"
                                    :key="row.claim.id"
                                    class="result-tile"
                                    :class="{
                                        related: peers.has( resultKey( row ) ),
                                        mentioned: mentions.has( resultKey( row ) ),
                                        comparing: first && resultKey( first ) === resultKey( row ),
                                    }"
                                    :data-status="row.status"
                                    :data-result-code="row.paper.id + ' ' + row.code"
                                    :data-linked="row.related?.length ? true : undefined"
                                    type="button"
                                    :tabindex="row === cursor ? 0 : -1"
                                    :aria-pressed="active === row"
                                    :aria-label="label( row )"
                                    :aria-description="
                                        peers.has( resultKey( row ) )
                                            ? 'Linked to the selected result'
                                            : mentions.get( resultKey( row ) )?.label
                                    "
                                    :title="label( row )"
                                    @click="select( resultKey( row ) )"
                                    @keydown="navigate( $event, row )"
                                >
                                    {{ row.code }}
                                    <span
                                        v-if="resultMarks( row ).length"
                                        class="tile-marks"
                                        aria-hidden="true"
                                    >
                                        <i
                                            v-for="kind in resultMarks( row )"
                                            :key="kind"
                                            :data-check="kind"
                                        ></i>
                                    </span>
                                </button>
                            </div>
                        </div>
                        <MatrixDetail
                            v-if="compact && active?.paper.id === line.paper.id"
                            :key="resultKey( active )"
                            v-bind="detail"
                            inline
                            v-on="actions"
                        />
                    </template>
                </section>
            </div>
            <MatrixDetail
                v-if="!compact && active"
                :key="resultKey( active )"
                v-bind="detail"
                v-on="actions"
            />
        </div>
    </div>
</template>

<style scoped>
.matrix {
    --matrix-top: 12px;
    font-size: 14px;
    line-height: 1.45;
}
.matrix.choosing {
    --matrix-top: 84px;
}
.matrix-key,
.matrix-key span,
h3,
.cells {
    display: flex;
    align-items: center;
}
.matrix-key {
    gap: 7px 22px;
    flex-wrap: wrap;
    padding: 15px 0 18px;
    font-size: 13px;
    color: var(--muted);
}
.matrix-key span {
    gap: 6px;
}
.matrix-key i {
    width: 14px;
    height: 14px;
    background: var(--cell);
    border-radius: 3px;
    border: 1px solid #778d82;
}
.matrix-key [data-status='reproducible'] i,
.result-tile[data-status='reproducible'] {
    border-radius: 18px;
}
.matrix-key b {
    color: var(--atlas-ink);
    font-variant-numeric: tabular-nums;
}
.matrix-key .link-key b[aria-hidden] {
    color: #985415;
    font-size: 12px;
}
.matrix-key .partner-key i {
    background: #fff;
    border: 2px solid #9e560c;
}
.matrix-key .mention-key i {
    background: #fff;
    border: 2px solid #246590;
}
.pair-count {
    margin-left: auto;
}
.matrix-notice {
    padding: 10px;
    background: #fcf5de;
    scroll-margin-top: var(--matrix-top);
}
.matrix-body {
    display: grid;
    align-items: start;
    gap: clamp(16px, 2vw, 32px);
    grid-template-columns: minmax(0, 1fr) clamp(300px, 27vw, 375px);
}
.columns,
.result-line {
    display: grid;
    grid-template-columns: minmax(178px, 23%) minmax(0, 1fr) minmax(128px, 21%);
    align-items: center;
    column-gap: 12px;
    padding: 9px 8px;
}
.single .columns,
.single .result-line {
    grid-template-columns: minmax(178px, 23%) minmax(0, 1fr);
}
.columns {
    padding-block: 5px;
    font-weight: 600;
    background: #fff;
    color: var(--atlas-muted);
    position: sticky;
    top: 0;
    z-index: 1;
    border-bottom: 1px solid var(--line);
}
.paper-column {
    display: flex;
    justify-content: space-between;
    align-items: center;
}
.paper-column button {
    border: 0;
    color: var(--green);
    font-size: 13px;
    padding: 6px 8px;
}
.choosing .columns {
    position: static;
}
.columns b {
    margin-left: 6px;
    font-variant-numeric: tabular-nums;
    color: var(--green);
}
h3 {
    margin: 0;
    justify-content: space-between;
    gap: 8px;
    padding: 8px 10px;
    font-size: 14px;
    line-height: 1.35;
    background: var(--area-wash);
    border-left: 3px solid var(--area-accent);
    color: var(--area-ink);
}
section + section {
    margin-top: 12px;
}
h3 small {
    white-space: nowrap;
    font-size: 12px;
    font-weight: 500;
}
.result-line {
    border-bottom: 1px solid #e3e9e6;
}
.result-line.current {
    background: #f6f9f8;
    box-shadow: inset 3px 0 var(--green);
}
.paper-label {
    display: grid;
    align-items: baseline;
    grid-template-columns: 4ch minmax(0, 1fr) auto;
    gap: 5px;
    font-size: 13px;
    line-height: 1.27;
    margin-left: 3px;
}
.paper-label b {
    color: var(--area-ink);
    font:
        650 13px ui-monospace,
        monospace;
}
.paper-label span {
    overflow-wrap: anywhere;
    font-weight: 550;
}
.paper-label small {
    font-size: 12px;
    color: var(--muted);
}
.cells {
    flex-wrap: wrap;
    gap: 5px;
}
.blank {
    color: #64766d;
}
.result-tile {
    position: relative;
    width: 34px;
    height: 30px;
    padding: 0;
    line-height: 1;
    font:
        600 13px system-ui,
        sans-serif;
    font-variant-numeric: tabular-nums;
    border-radius: 5px;
    border: 1px solid #778d82;
    color: #1d352c;
    background: var(--cell);
    scroll-margin-block: calc(var(--matrix-top) + 50px) 16px;
}
.result-tile[data-status='supported'] {
    color: #fff;
    border-color: #145c40;
}
.result-tile[data-status='fixed'] {
    border-color: #7eb69a;
}
.result-tile[data-status='lean'],
.result-tile[data-status='reproducible'] {
    border-color: #13487c;
    color: #fff;
}
.result-tile:has(.tile-marks) {
    padding-bottom: 4px;
}
.result-tile[data-linked]::after {
    content: '';
    position: absolute;
    width: 6px;
    height: 6px;
    right: 1px;
    top: 1px;
    transform: rotate(45deg);
    background: #a05a13;
    box-shadow: 0 0 0 1px #fff;
}
.result-tile.related,
.result-tile.mentioned {
    --partner: #9e560c;
    border-color: var(--partner);
    box-shadow:
        0 0 0 1px var(--partner),
        inset 0 0 0 1px #fff;
}
.result-tile.mentioned {
    --partner: #246590;
}
.result-tile.comparing {
    box-shadow: 0 0 0 2px #4274b2;
}
.result-tile[aria-pressed='true'],
.result-tile:hover {
    outline: 2px solid #163d30;
    outline-offset: 1px;
}
.result-tile:focus-visible {
    outline: 3px solid #162d5c;
    outline-offset: 1px;
}
@media (max-width: 1130px) {
    .columns,
    .result-line {
        column-gap: 8px;
    }
    .result-tile {
        width: 32px;
    }
}
@media (max-width: 900px) {
    .pair-count {
        margin-left: 0;
    }
    .matrix-body {
        display: block;
    }
    .matrix-key {
        gap: 6px 14px;
        font-size: 12px;
    }
    .matrix.choosing {
        --matrix-top: 132px;
    }
    .result-tile {
        width: 39px;
        height: 38px;
    }
}
@media (max-width: 640px) {
    .result-line,
    .single .result-line {
        grid-template-columns: repeat(2, minmax(0, 1fr));
        padding: 12px;
        gap: 10px;
    }
    .paper-label {
        margin: 0;
        grid-column: 1 / -1;
    }
    .cells {
        grid-column: 1 / -1;
        gap: 6px;
    }
    .cells:has(.blank) {
        display: none;
    }
    .columns,
    .single .columns {
        display: flex;
        justify-content: space-between;
        font-size: 13px;
    }
    .paper-column > span {
        display: none;
    }
    .paper-column button {
        padding-inline: 0;
    }
    .result-tile {
        scroll-margin-top: calc(var(--matrix-top) + 80px);
    }
}
</style>
