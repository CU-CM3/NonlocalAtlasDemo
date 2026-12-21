<script setup>
import { computed, inject, nextTick, onDeactivated, ref, shallowRef, watch } from 'vue';
import { resultRowsKey } from '../result-search.js';
import { packetKey } from '../packet-selection.js';
import {
    pathAddress,
    pathAlternatives,
    pathPacket,
    readingGraph,
    readPath,
} from '../path-reader.js';
import { resultPathFor } from '../galaxy/resultPaths.js';
import { comparisonHref, galaxyResultHref } from '../router/index.js';
import { textTitle } from '../reading.js';
import { downloadJson } from '../download.js';
import SearchLink from '../components/SearchLink.vue';
import PathDiagram from '../components/PathDiagram.vue';
import PathSteps from '../components/PathSteps.vue';

const { hash } = defineProps( { hash: String } );
const emit = defineEmits( [ 'replace' ] );
const packet = inject( packetKey );
const results = inject( resultRowsKey ).value;
const graph = readingGraph( results );
const path = computed( () => readPath( graph, hash ) );
const alternatives = computed( () => pathAlternatives( graph, path.value ) );
const controls = ref( null );
const diagram = ref( null );
const steps = ref( null );
const extra = ref( false );
const toggle = ref( null );
const pointed = shallowRef();
const focused = shallowRef();
const highlight = computed( () => pointed.value ?? focused.value );
const starts = groups( graph.rows, ( row ) => row.planet.id + ' · ' + row.planet.paper.shortTitle );
const ends = computed( () => {
    const { rows, distance } = path.value.destinations;
    return groups(
        [ ...rows ].sort( ( a, b ) => distance( a ) - distance( b ) ),
        ( row ) => count( distance( row ), 'step' ),
    );
} );
const sites = computed( () => path.value.nodes.map( ( node ) => node.site ) );
const missing = computed( () => sites.value.filter( ( site ) => !packet.has( site ) ).length );
const papers = computed( () => new Set( sites.value.map( ( site ) => site.paper.id ) ).size );

// The diagram and reading order use the same result keys and source records.
// A stationary pointer can cross several links during a keyboard jump. Only
// an actual pointer movement should replace the keyboard preview.
let pointerX, pointerY;
function rememberPoint( event ) {
    pointerX = event.clientX;
    pointerY = event.clientY;
}
function track( item ) {
    return {
        pointermove( event ) {
            if ( event.pointerType === 'touch' || event.buttons ) return;
            if ( focused.value && event.clientX === pointerX && event.clientY === pointerY ) return;
            pointed.value = item;
        },
        pointerleave() {
            if ( pointed.value === item ) pointed.value = undefined;
        },
        focusin() {
            pointed.value = undefined;
            focused.value = item;
        },
        focusout() {
            if ( focused.value === item ) focused.value = undefined;
        },
    };
}
function clearPreview() {
    pointed.value = focused.value = undefined;
}
watch( path, clearPreview );
onDeactivated( clearPreview );

function count( n, name ) {
    return n + ' ' + name + ( n === 1 ? '' : 's' );
}
function groups( rows, label ) {
    const ordered = new Map();
    for ( const row of rows ) {
        const group = label( row );
        if ( !ordered.has( group ) ) ordered.set( group, [] );
        ordered.get( group ).push( row );
    }
    return ordered;
}
function caption( row ) {
    return [
        row.planet.id + ' ' + row.site.code,
        row.site.numbering.caption,
        textTitle( row.site.claim.title ),
    ]
        .filter( Boolean )
        .join( ' · ' );
}
function choose( start, end, option = 1, stop ) {
    const next = resultPathFor( graph, start, end, option );
    if ( next ) emit( 'replace', pathAddress( { ...next, stop } ) );
}
function reverse() {
    const { start, end, option, stop, steps } = path.value;
    choose( end, start, option, stop === undefined ? undefined : steps.length - stop );
}
function first( id ) {
    const row = graph.byKey.get( id );
    if ( row === path.value.end ) return reverse();
    const end = graph.reach( row ).has( path.value.end.key ) ? path.value.end : undefined;
    choose( row, end );
}
function alternative( delta ) {
    const { start, end, count, option, stop } = path.value;
    choose( start, end, 1 + ( ( option - 1 + count + delta ) % count ), stop );
}
function save( event ) {
    if ( missing.value ) packet.add( sites.value );
    else packet.show( event.currentTarget );
}
function download() {
    downloadJson( 'atlas-result-path.json', pathPacket( path.value, location.href ) );
}
async function jump( stop ) {
    if ( path.value.stop !== stop ) {
        emit( 'replace', pathAddress( { ...path.value, stop } ) );
        await nextTick();
    }
    if ( stop !== undefined ) return steps.value.inspect( stop );
    controls.value.focus( { preventScroll: true } );
    controls.value.scrollIntoView( { block: 'start' } );
}
// A change in window size can move the reading order below the diagram
// or move a header action into the compact menu.
async function restore( target ) {
    if ( target.closest( '.path-actions' ) && !target.offsetWidth ) extra.value = true;
    await nextTick();
    const control = target.getClientRects().length ? target : controls.value;
    if ( !control?.isConnected ) return;
    control.focus( { preventScroll: true } );
    control.scrollIntoView( { block: 'center', inline: 'nearest' } );
}
defineExpose( { path, jump, restore } );
function revealControl( { target } ) {
    // Tab can stop on a sliver of the next source or a partially visible
    // result at the edge of a wide diagram.
    if ( target.matches( ':focus-visible' ) )
        target.scrollIntoView( { block: 'nearest', inline: 'nearest' } );
}
function closeActions() {
    if ( !extra.value || !toggle.value?.offsetWidth ) return;
    extra.value = false;
    toggle.value.focus();
}
</script>

<template>
    <article
        class="path-reader"
        @focusin="revealControl"
        @pointermove="rememberPoint"
        @pointerdown="rememberPoint"
    >
        <header class="heading" @keydown.esc="closeActions">
            <h1 tabindex="-1">Result paths</h1>
            <template v-if="path">
                <a
                    class="galaxy-path"
                    :href="
                        galaxyResultHref(
                            'result-path',
                            path.start.site,
                            path.end.site,
                            path.option,
                            path.stop,
                        )
                    "
                    :aria-label="
                        path.stop === undefined
                            ? 'View this path in Galaxy'
                            : 'View ' + path.nodes[ path.stop ].key + ' in Galaxy orbit'
                    "
                >
                    <svg viewBox="0 0 24 24" aria-hidden="true">
                        <circle cx="12" cy="12" r="7" />
                        <ellipse cx="12" cy="12" rx="13" ry="3" transform="rotate(-36 12 12)" />
                    </svg>
                    Galaxy
                </a>
                <button
                    type="button"
                    class="toggle-actions"
                    ref="toggle"
                    aria-controls="path-actions"
                    aria-label="Path actions"
                    title="Path actions"
                    :aria-expanded="extra"
                    @click="extra = !extra"
                >
                    <svg viewBox="0 0 20 20" aria-hidden="true">
                        <path d="M3 10h1m5.5 0h1m5.5 0h1" stroke-width="3" />
                    </svg>
                </button>
            </template>
            <div v-if="path" id="path-actions" class="path-actions" :class="{ extra }">
                <SearchLink :href="pathAddress( path )" subject="path" />
                <button type="button" @click="download">Download JSON</button>
                <button
                    type="button"
                    class="add-results"
                    @click="save"
                    :aria-haspopup="missing ? undefined : 'dialog'"
                    :aria-controls="missing ? undefined : 'packet-dialog'"
                >
                    {{
                        missing
                            ? 'Save ' + count( missing, 'result' )
                            : 'Open packet (' + packet.saved.value.length + ')'
                    }}
                </button>
                <a :href="comparisonHref( path.start.site, path.end.site )">Compare endpoints</a>
            </div>
        </header>
        <template v-if="path">
            <p v-if="packet.temporary.value && packet.saved.value.length" role="status">
                These saved results are temporary. Download your packet before you reload the page.
            </p>
            <div class="choices">
                <label>
                    Start result
                    <select
                        ref="controls"
                        :value="path.start.key"
                        :title="caption( path.start )"
                        @change="first( $event.target.value )"
                    >
                        <optgroup v-for="[ name, rows ] in starts" :label="name" :key="name">
                            <option v-for="row in rows" :key="row.key" :value="row.key">
                                {{ caption( row ) }}
                            </option>
                        </optgroup>
                    </select>
                </label>
                <button
                    type="button"
                    class="reverse"
                    aria-label="Reverse path"
                    title="Reverse path"
                    @click="reverse"
                >
                    <svg viewBox="0 0 24 24" aria-hidden="true">
                        <path d="M3 8h17l-5-5M21 16H4l5 5" />
                    </svg>
                </button>
                <label>
                    End result
                    <select
                        :value="path.end.key"
                        :title="caption( path.end )"
                        @change="choose( path.start, graph.byKey.get( $event.target.value ) )"
                    >
                        <optgroup v-for="[ name, rows ] in ends" :label="name" :key="name">
                            <option v-for="row in rows" :key="row.key" :value="row.key">
                                {{ caption( row ) }}
                            </option>
                        </optgroup>
                    </select>
                </label>
            </div>
            <div class="path-columns">
                <div class="path-overview">
                    <div class="route-summary">
                        <div class="path-stats" role="status">
                            <span class="sr-only">
                                {{ path.start.key }} to {{ path.end.key }} ·
                            </span>
                            <b>{{ count( path.steps.length, 'step' ) }}</b>
                            <span class="totals">
                                · {{ count( path.nodes.length, 'result' ) }} ·
                                {{ count( papers, 'paper' ) }}
                            </span>
                            <span v-if="path.count > 1" class="sr-only">
                                · Path {{ path.option }} of {{ path.count }}
                            </span>
                        </div>
                        <div v-if="path.count > 1" class="alternatives">
                            <button
                                type="button"
                                aria-label="Previous shortest path"
                                @click="alternative( -1 )"
                            >
                                <svg viewBox="0 0 20 20" aria-hidden="true">
                                    <path d="m13 4-6 6 6 6" />
                                </svg>
                            </button>
                            <span class="alt-label">
                                Path {{ path.option }} of {{ path.count }}
                            </span>
                            <span class="compact-alt" aria-hidden="true">
                                {{ path.option }} / {{ path.count }}
                            </span>
                            <button
                                type="button"
                                aria-label="Next shortest path"
                                @click="alternative( 1 )"
                            >
                                <svg viewBox="0 0 20 20" aria-hidden="true">
                                    <path d="m7 4 6 6-6 6" />
                                </svg>
                            </button>
                        </div>
                        <button class="skip" type="button" @click="jump( 0 )">Read steps ↓</button>
                    </div>
                    <PathDiagram
                        ref="diagram"
                        :graph="graph"
                        :path="path"
                        :alternatives="alternatives"
                        :highlight="highlight"
                        :track="track"
                        @choose="choose"
                        @reverse="reverse"
                        @read-step="steps.readStep( $event )"
                        @inspect="jump"
                    />
                    <details class="method">
                        <summary>How the Atlas finds a path</summary>
                        <p>
                            The full Atlas has {{ results.length }} results.
                            {{ graph.rows.length }} have a recorded connection to another result.
                            The end list includes the
                            {{ count( path.destinations.rows.length, 'result' ) }} you can reach from
                            {{ path.start.key }}.
                        </p>
                        <p>
                            An arrow points to a result named in the Atlas text for the same paper.
                            A dashed line joins two results named in one cross-paper record. A paper
                            citation alone cannot create a step.
                        </p>
                        <p>
                            Each path uses the fewest steps. Multiple records between the same
                            results count as one step. A link between two results at the same
                            distance from the start cannot shorten the path. The Atlas lists these
                            links below the diagram.
                        </p>
                        <p>
                            T marks theory and N marks numerical work. The color shows the Atlas
                            assessment for that result version. Read the recorded scope before you
                            interpret an assessment.
                        </p>
                    </details>
                </div>
                <PathSteps
                    ref="steps"
                    :path="path"
                    :alternatives="alternatives"
                    :highlight="highlight"
                    :track="track"
                    @locate-step="diagram.locateStep( $event )"
                />
            </div>
            <button type="button" class="back" @click="jump()">↑ Back to path controls</button>
        </template>
        <div v-else class="unavailable">
            <p>
                This path is unavailable. The two result versions must have a recorded connection or
                a path between them.
            </p>
            <a v-if="graph.first" href="#paths">Explore available paths</a>
            <a href="#results?view=matrix">Open the result matrix</a>
        </div>
    </article>
</template>

<style scoped>
.path-reader {
    max-width: 1550px;
    margin-inline: auto;
    --path-gap: clamp(18px, 2.2vw, 42px);
    line-height: 1.5;
    /* Replacing one reading order with another can change every row. */
    overflow-anchor: none;
}
.path-reader :deep(:is(a, button, summary, input, select, [tabindex])) {
    scroll-margin-block: calc(var(--bar-height) + 12px) 12px;
}
.heading,
.galaxy-path,
.path-actions,
.path-actions a,
.route-summary,
.alternatives {
    display: flex;
    align-items: center;
    gap: 8px;
}
.heading,
.route-summary {
    justify-content: space-between;
    flex-wrap: wrap;
    gap: 10px 16px;
}
.path-reader h1 {
    margin: 0 auto 0 0;
}
.heading {
    column-gap: 8px;
}
.toggle-actions,
.compact-alt {
    display: none;
}
.path-actions {
    flex-wrap: wrap;
}
.path-actions :is(a, button),
.path-actions :deep(.search-link button),
.toggle-actions,
.galaxy-path,
.reverse,
.back,
.skip {
    font-size: 14px;
    font-weight: 500;
    padding: 8px 13px;
    min-height: 42px;
    border-radius: 6px;
    color: var(--green);
    border: 1px solid #bfd0c6;
    text-decoration: none;
    justify-content: center;
}
.path-actions a:hover {
    background: #eef6f1;
}
.galaxy-path {
    background: var(--green);
    color: white;
    border-color: var(--green);
}
.galaxy-path:hover {
    background: #183e30;
}
svg {
    width: 19px;
    height: 19px;
    fill: none;
    stroke: currentColor;
    stroke-width: 1.6;
    stroke-linejoin: round;
    stroke-linecap: round;
}
.choices {
    display: grid;
    grid-template-columns: minmax(0, 1fr) 44px minmax(0, 1fr);
    gap: 14px;
    align-items: end;
    border-bottom: 1px solid var(--line);
    padding-bottom: 22px;
    margin: 22px 0;
}
.choices label {
    font-weight: 600;
    font-size: 14px;
}
.choices select {
    display: block;
    width: 100%;
    min-width: 0;
    overflow: hidden;
    margin-top: 5px;
    font-size: 15px;
    padding: 8px 12px;
    font-weight: 400;
    color: inherit;
    background-color: white;
    border: 1px solid #adc2b5;
    border-radius: 6px;
    height: 44px;
    text-overflow: ellipsis;
    scroll-margin-top: calc(var(--bar-height) + 24px);
}
.reverse {
    height: 44px;
    display: grid;
    place-items: center;
    padding: 0;
}
.path-columns {
    display: grid;
    grid-template-columns: minmax(0, 1fr) minmax(372px, 34%);
    gap: var(--path-gap);
    align-items: start;
}
.path-overview {
    min-width: 0;
}
.route-summary {
    min-height: 38px;
    margin-bottom: 14px;
    color: var(--muted);
    font-size: 15px;
}
.path-stats b {
    color: var(--green);
    font:
        500 25px Georgia,
        serif;
}
.alternatives {
    color: var(--green);
    font-size: 14px;
    font-weight: 600;
    font-variant-numeric: tabular-nums;
}
.alternatives button {
    min-height: 36px;
    min-width: 36px;
    border-radius: 5px;
    padding: 3px;
    color: inherit;
    display: grid;
    place-items: center;
}
.method {
    margin-top: 16px;
    font-size: 14px;
    color: var(--muted);
}
.method summary {
    color: var(--green);
    font-weight: 600;
    padding: 5px 0;
}
.method p {
    margin: 8px 0;
}
.skip {
    display: none;
}
.back {
    display: block;
    margin: 22px 0 0 auto;
}
.unavailable a {
    margin-right: 16px;
}
@media (min-width: 1021px) and (min-height: 830px) {
    .path-overview:not(:has(details[open], .plot.tall)) {
        position: sticky;
        top: calc(var(--bar-height) + 16px);
    }
}
@media (max-width: 1020px) {
    .path-columns {
        display: block;
    }
    .skip {
        display: inline-block;
        border: 0;
        padding-inline: 0;
        text-decoration: underline;
    }
    .path-overview {
        margin-bottom: 22px;
    }
    .back {
        margin-left: 0;
    }
}
@media (max-width: 930px) {
    .toggle-actions {
        display: grid;
        place-items: center;
        height: 42px;
        width: 42px;
        padding: 0;
    }
    .toggle-actions[aria-expanded='true'] {
        background: #eef6f1;
    }
    .path-actions {
        width: 100%;
        justify-content: flex-end;
    }
    .path-actions:not(.extra) {
        display: none;
    }
}
@media (max-width: 740px) {
    .choices {
        gap: 8px;
        margin: 14px 0 8px;
        padding-bottom: 12px;
    }
    .choices select {
        font-size: 16px;
        padding-inline-start: 7px;
    }
    .route-summary {
        gap: 6px 10px;
        margin-bottom: 10px;
    }
}
@media (max-width: 540px) {
    .path-actions {
        display: grid;
        width: 100%;
        grid-template-columns: repeat(2, minmax(0, 1fr));
    }
    .path-actions :deep(.search-link button) {
        width: 100%;
    }
    .path-actions :deep(.search-link:has(input, small:not(:empty))) {
        grid-column: 1 / -1;
    }
    .path-actions :is(a, button),
    .path-actions :deep(.search-link button) {
        font-size: 13px;
        padding-inline: 5px;
    }
    .path-stats {
        font-size: 14px;
    }
    .path-stats b {
        font-size: 20px;
    }
    .path-stats .totals,
    .alt-label {
        display: none;
    }
    .compact-alt {
        display: inline;
    }
    .alternatives {
        font-size: 13px;
        gap: 6px;
    }
    .alternatives button {
        min-width: 38px;
        min-height: 38px;
    }
    .skip {
        font-size: 13px;
    }
}
@media (max-width: 370px) {
    .path-reader h1 {
        font-size: 25px;
    }
    .galaxy-path {
        gap: 4px;
        padding-inline: 7px;
    }
    .choices {
        gap: 5px;
    }
    .route-summary {
        column-gap: 5px;
    }
}
</style>
