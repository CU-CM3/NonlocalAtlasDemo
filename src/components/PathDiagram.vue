<script setup>
import { computed, nextTick, onActivated, onBeforeUnmount, onMounted, ref, watch } from 'vue';
import { confidenceLabels } from '../contributions.js';
import { relationTypes } from '../paper-relations.js';
import { resultCaption } from '../result-numbers.js';
import { pathLayers, chartBox, placeChart, chartNeighbor } from '../path-layout.js';
import { rich, textTitle } from '../reading.js';
import { pathReaderHref } from '../router/index.js';

const { graph, path, alternatives, highlight } = defineProps( {
    graph: Object,
    path: Object,
    alternatives: Array,
    highlight: [ String, Object ],
    track: Function,
} );
const emit = defineEmits( [ 'choose', 'inspect', 'reverse', 'read-step' ] );
const frame = ref( null );
const width = ref( 720 );
const mode = ref( '' );
const all = computed( () => pathLayers( graph, path, true ) );
const shortest = computed( () => pathLayers( graph, path, false ) );
const fullBox = computed( () => chartBox( all.value, width.value ) );
const showAll = computed( () =>
    mode.value
        ? mode.value === 'all'
        : fullBox.value.width <= width.value && ( width.value > 540 || fullBox.value.height <= 530 ),
);
const diagram = computed( () => ( showAll.value ? all.value : shortest.value ) );
const box = computed( () => chartBox( diagram.value, width.value ) );
const chart = computed( () => placeChart( diagram.value, box.value ) );
const canNarrow = computed( () => all.value.rows.length > shortest.value.rows.length );
const focused = ref( '' );
const pair = computed( () => ( typeof highlight === 'object' ? highlight : undefined ) );
const preview = computed( () => highlight || focused.value || path.nodes[ path.stop ]?.key );
const linkPreviews = computed( () =>
    diagram.value.arcs.filter( ( arc ) => arc.active ).concat( diagram.value.sameLevel ),
);
const shift = ref( 0 );
const limit = computed( () => Math.max( 0, chart.value.width - width.value ) );
let observer;
let resize;
onActivated( () => {
    // Apply the current layout before the reader restores a source link.
    width.value = frame.value.clientWidth;
} );
onMounted( () => {
    width.value = frame.value.clientWidth;
    observer = new ResizeObserver( () => {
        if ( !frame.value?.clientWidth || frame.value.clientWidth === width.value ) return;
        // Changing direction also resizes the drawing. Finish this delivery
        // before asking the browser to lay it out in the new direction.
        cancelAnimationFrame( resize );
        resize = requestAnimationFrame( () => {
            if ( frame.value?.clientWidth ) width.value = frame.value.clientWidth;
        } );
    } );
    observer.observe( frame.value );
} );
onBeforeUnmount( () => {
    observer?.disconnect();
    cancelAnimationFrame( resize );
} );
watch(
    () => path.start,
    () => ( mode.value = '' ),
);
watch( diagram, ( next ) => {
    if ( !next.rows.some( ( node ) => node.row.key === focused.value ) ) focused.value = '';
} );
watch( [ showAll, width, () => path.start, () => path.end ], async () => {
    const drawing = frame.value;
    const hadFocus = drawing?.parentElement?.contains( document.activeElement );
    await nextTick();
    if ( !drawing?.clientWidth ) return;
    // A narrower view can remove the focused branch or pan button.
    if ( hadFocus && document.activeElement === document.body ) return locateEnd();
    if ( drawing.contains( document.activeElement ) ) return reveal( document.activeElement );
    if ( !limit.value ) return;
    // Center the active path if it fits. Otherwise start with the first result.
    const active = [ ...chart.value.positions.values() ].filter( ( p ) => p.row.active );
    const xs = active.map( ( p ) => p.x );
    const first = Math.min( ...xs );
    const last = Math.max( ...xs );
    const fits = last - first + chart.value.nodeWidth + 12 <= width.value;
    drawing.scrollLeft = ( fits ? ( first + last ) / 2 : xs[ 0 ] ) - width.value / 2;
    shift.value = drawing.scrollLeft;
} );

function pan( direction ) {
    frame.value.scrollLeft += direction * Math.round( width.value * 0.7 );
}
function reveal( button, alignment = 'nearest' ) {
    button.focus( { preventScroll: true } );
    button.scrollIntoView( { block: alignment, inline: alignment } );
}
function locateEnd() {
    const end = diagram.value.rows.findIndex( ( node ) => node.row === path.end );
    reveal( frame.value.querySelectorAll( '[data-path-node]' )[ end ], 'center' );
}
function locateStep( position ) {
    reveal( frame.value.querySelectorAll( '.step-marker' )[ position ], 'center' );
}
defineExpose( { locateStep } );

function describes( arc ) {
    return arc.records[ 0 ] === pair.value;
}
function direction( { forward, reverse } ) {
    if ( forward ) return reverse ? '↔' : '→';
    return reverse ? '←' : '┄';
}
function description( entries ) {
    if ( !entries[ 0 ].mention )
        return entries.map( ( { link } ) => relationTypes[ link.type ].label ).join( ' · ' );
    if ( entries.length > 1 ) return 'Mutual mentions';
    const { from, number } = entries[ 0 ].mention;
    return from.claim.paperId + ' ' + from.code + ' mentions ' + number;
}
function stepLabel( arc ) {
    return (
        'Read sources for step ' +
        arc.next.depth +
        ' · ' +
        code( arc.previous.row ) +
        ' and ' +
        code( arc.next.row ) +
        ' · ' +
        description( arc.records )
    );
}

function arrow( arc, present ) {
    if ( present ) return arc.active ? 'url(#route-arrow)' : 'url(#branch-arrow)';
}
function branch( row ) {
    return alternatives.find( ( choice ) => choice.row === row );
}
function action( row ) {
    if ( !showAll.value ) {
        const choice = branch( row );
        return choice ? 'Switch to path ' + choice.option : 'Read result';
    }
    if ( row === path.start ) return 'Reverse path';
    return row === path.end ? 'Read end result' : 'Set end result';
}
function label( node ) {
    const { row } = node;
    return [
        action( row ),
        row.key,
        resultCaption( row.site ),
        textTitle( row.site.claim.title ),
        confidenceLabels[ row.site.status ],
        node.depth + ( node.depth === 1 ? ' step' : ' steps' ),
    ].join( ' · ' );
}
function neighbors( node ) {
    return [ ...node.before, ...node.after, ...node.same ]
        .map( ( edge ) => {
            const left = edge.previous === node;
            const other = left ? edge.next : edge.previous;
            if ( edge.forward && edge.reverse ) return 'Mutual mentions with ' + other.row.key;
            if ( left ? edge.forward : edge.reverse ) return 'Mentions ' + other.row.key;
            if ( left ? edge.reverse : edge.forward ) return 'Mentioned by ' + other.row.key;
            return 'Shares a source record with ' + other.row.key;
        } )
        .join( '. ' );
}
function code( row ) {
    return row.planet.id + ' ' + row.site.code;
}
function toggleLinks( { currentTarget } ) {
    // The two diagram modes can have different links. Keep the open list
    // intact if the reader turns the device while viewing a source.
    if ( currentTarget.open && !mode.value ) mode.value = showAll.value ? 'all' : 'short';
}
function navigate( event, node ) {
    if ( event.altKey || event.ctrlKey || event.metaKey || event.shiftKey ) return;
    const target = chartNeighbor( diagram.value, node, chart.value.vertical, event.key );
    if ( !target ) return;
    event.preventDefault();
    const index = diagram.value.rows.indexOf( target );
    reveal( frame.value.querySelectorAll( '[data-path-node]' )[ index ] );
}
function choose( event, row ) {
    if ( !showAll.value || row === path.end ) {
        const choice = branch( row );
        if ( !choice ) return emit( 'inspect', path.nodes.indexOf( row ) );
        event.currentTarget.focus( { preventScroll: true } );
        return emit( 'choose', path.start, path.end, choice.option, path.stop );
    }
    event.currentTarget.focus( { preventScroll: true } );
    if ( row === path.start ) emit( 'reverse' );
    else emit( 'choose', path.start, row );
}
</script>

<template>
    <div class="path-chart">
        <div class="chart-tools">
            <div
                v-if="canNarrow"
                class="chart-mode"
                role="group"
                aria-label="Results on the diagram"
            >
                <button type="button" :aria-pressed="showAll" @click="mode = 'all'">
                    All {{ all.rows.length }} results
                </button>
                <button type="button" :aria-pressed="!showAll" @click="mode = 'short'">
                    {{ path.count > 1 ? 'Paths' : 'Path' }} to {{ path.end.planet.id }}
                    {{ path.end.site.code }}
                </button>
            </div>
            <strong v-else>{{ all.rows.length }} connected results</strong>
            <div class="chart-legend">
                <span>
                    <svg viewBox="0 0 26 12" aria-hidden="true">
                        <path d="M1 6H24M18 1L24 6L18 11" />
                    </svg>
                    Text mention
                </span>
                <span>
                    <svg viewBox="0 0 26 12" aria-hidden="true">
                        <path d="M1 6H25" stroke-dasharray="5 3" />
                    </svg>
                    Cross-paper link
                </span>
            </div>
        </div>
        <p class="sr-only" id="diagram-help">
            Use the arrow keys to move between results. Press Enter to select a result.
            <template v-if="showAll">
                Select the start to reverse the path. Select the end to read its details.
            </template>
        </p>
        <div v-if="limit" class="diagram-pan" role="group" aria-label="Move across the diagram">
            <button
                type="button"
                aria-label="Scroll diagram left"
                :aria-disabled="shift <= 1"
                @click="pan( -1 )"
            >
                <svg viewBox="0 0 20 20" aria-hidden="true"><path d="m12 4-6 6 6 6" /></svg>
            </button>
            <button type="button" @click="locateEnd">
                <svg viewBox="0 0 20 20" aria-hidden="true">
                    <circle cx="10" cy="10" r="6.5" />
                    <path d="M10 1v5m0 8v5M1 10h5m8 0h5" />
                </svg>
                Locate {{ path.end.planet.id }} {{ path.end.site.code }}
            </button>
            <button
                type="button"
                aria-label="Scroll diagram right"
                :aria-disabled="shift >= limit - 1"
                @click="pan( 1 )"
            >
                <svg viewBox="0 0 20 20" aria-hidden="true"><path d="m8 4 6 6-6 6" /></svg>
            </button>
        </div>
        <div
            ref="frame"
            class="drawing"
            tabindex="-1"
            role="group"
            aria-label="Results by number of steps"
            aria-describedby="diagram-help diagram-actions"
            @scroll.passive="shift = $event.currentTarget.scrollLeft"
        >
            <div
                class="plot"
                :class="{
                    vertical: chart.vertical,
                    tall: chart.height > 440,
                    stacked: chart.stacked,
                }"
                :style="{ width: chart.width + 'px', height: chart.height + 'px' }"
            >
                <svg aria-hidden="true" :viewBox="'0 0 ' + chart.width + ' ' + chart.height">
                    <defs>
                        <marker
                            v-for="kind in [ 'branch', 'route' ]"
                            :key="kind"
                            :id="kind + '-arrow'"
                            markerWidth="11"
                            markerHeight="12"
                            refX="9"
                            refY="6"
                            markerUnits="userSpaceOnUse"
                            orient="auto-start-reverse"
                        >
                            <path d="M2 1L9 6L2 11" :class="kind" />
                        </marker>
                    </defs>
                    <path
                        v-for="{ arc, curve } in chart.edges"
                        :key="arc.previous.row.key + '-' + arc.next.row.key"
                        :class="[
                            arc.active ? 'route' : 'branch',
                            { shared: !arc.forward && !arc.reverse, traced: describes( arc ) },
                        ]"
                        :d="curve"
                        :marker-start="arrow( arc, arc.reverse )"
                        :marker-end="arrow( arc, arc.forward )"
                    />
                </svg>
                <span
                    v-for="place in chart.labels"
                    :key="place.depth"
                    aria-hidden="true"
                    class="distance"
                    :style="{ left: place.x + 'px', top: place.y + 'px' }"
                >
                    {{
                        chart.vertical
                            ? place.depth
                            : place.depth
                              ? place.depth + ( place.depth === 1 ? ' step' : ' steps' )
                              : 'Start'
                    }}
                </span>
                <button
                    v-for="{ row: node, x, y } in chart.positions.values()"
                    :key="node.row.key"
                    type="button"
                    class="stop"
                    :data-path-node="node.row.key"
                    :data-distance="node.depth"
                    :data-status="node.row.site.status"
                    :style="{
                        left: x + 'px',
                        top: y + 'px',
                        width: chart.nodeWidth + 'px',
                        height: chart.nodeHeight + 'px',
                    }"
                    :class="{
                        active: node.active,
                        endpoint: node.row === path.start || node.row === path.end,
                        preview: preview === node.row.key,
                        paired: pair?.from === node.row.key || pair?.to === node.row.key,
                        small: chart.nodeWidth < 92,
                    }"
                    :aria-label="label( node )"
                    :title="action( node.row ) + ' · ' + resultCaption( node.row.site )"
                    :aria-description="neighbors( node )"
                    :aria-pressed="showAll ? node.row === path.end : undefined"
                    :aria-current="
                        !showAll && node.row === ( path.nodes[ path.stop ] || path.end )
                            ? 'step'
                            : undefined
                    "
                    :tabindex="( focused || path.end.key ) === node.row.key ? 0 : -1"
                    @click="choose( $event, node.row )"
                    @keydown="navigate( $event, node )"
                    @focus="focused = node.row.key"
                    @blur="focused = ''"
                    v-on="track( node.row.key )"
                >
                    <span>
                        <i :class="node.row.site.section"></i>
                        {{ node.row.planet.id }} {{ node.row.site.code }}
                    </span>
                    <small v-if="chart.caption">{{ resultCaption( node.row.site ) }}</small>
                </button>
                <button
                    v-for="{ arc, x, y } in chart.steps"
                    :key="arc.next.depth"
                    type="button"
                    class="step-marker"
                    :class="{ cross: !arc.forward && !arc.reverse, traced: describes( arc ) }"
                    :style="{ left: x + 'px', top: y + 'px' }"
                    :aria-label="stepLabel( arc )"
                    :title="stepLabel( arc )"
                    v-on="track( arc.records[ 0 ] )"
                    @click="emit( 'read-step', arc.previous.depth )"
                >
                    <span>{{ arc.next.depth }}</span>
                </button>
            </div>
        </div>
        <!-- All previews occupy one grid cell. A longer title must not move
             the source links below a reader's finger between touch and click. -->
        <div class="preview-text">
            <div
                v-for="arc in linkPreviews"
                :key="arc.previous.row.key + ':' + arc.next.row.key"
                class="preview-row pair-text"
                :aria-hidden="!describes( arc )"
            >
                <div>
                    <b>
                        {{ code( arc.previous.row ) }}
                        {{ direction( arc ) }}
                        {{ code( arc.next.row ) }}
                    </b>
                    <span>
                        {{ arc.forward || arc.reverse ? 'Atlas text' : 'Cross-paper link' }}
                    </span>
                </div>
                <span>{{ description( arc.records ) }}</span>
            </div>
            <div
                v-for="{ row } in all.rows"
                class="preview-row"
                :key="row.key"
                :aria-hidden="row.key !== ( preview || path.end.key )"
                :data-status="row.site.status"
            >
                <div>
                    <b>{{ row.planet.id }} {{ row.site.code }}</b>
                    <span>{{ resultCaption( row.site ) }}</span>
                    <span class="level">
                        <i :class="row.site.section"></i>
                        {{ confidenceLabels[ row.site.status ] }}
                    </span>
                </div>
                <span v-html="rich( row.site.claim.title )"></span>
            </div>
        </div>
        <p class="instructions" id="diagram-actions">
            <span v-if="limit">Scroll across the diagram.</span>
            Select a numbered circle to read the sources for that step.
            <template v-if="showAll">
                Select a result to change the end. Each {{ chart.vertical ? 'row' : 'column' }} is
                one step farther from {{ code( path.start ) }}.
            </template>
            <template v-else-if="path.count > 1">
                Select another branch to switch paths. Select a result on the current path to read
                its source.
            </template>
            <template v-else>
                Select a result to read its source. Use the end list to choose another destination.
            </template>
        </p>
        <details v-if="diagram.sameLevel.length" class="other-links" @toggle="toggleLinks">
            <summary>
                {{ diagram.sameLevel.length }}
                {{ diagram.sameLevel.length === 1 ? 'other link' : 'other links' }}
                between these results
            </summary>
            <p>
                Both results in each pair are the same number of steps from
                {{ path.start.planet.id }} {{ path.start.site.code }}. Open a pair to read its
                sources.
            </p>
            <a
                v-for="edge in diagram.sameLevel"
                :key="edge.previous.row.key + ':' + edge.next.row.key"
                :href="pathReaderHref( edge.previous.row.site, edge.next.row.site )"
                :class="{ traced: describes( edge ) }"
                v-on="track( edge.records[ 0 ] )"
            >
                <b>
                    {{ code( edge.previous.row ) }}
                    <span aria-hidden="true">
                        {{ direction( edge ) }}
                    </span>
                    <span class="sr-only">
                        {{ edge.forward && !edge.reverse ? 'mentions' : 'and' }}
                    </span>
                    {{ code( edge.next.row ) }}
                </b>
                <span>
                    {{
                        edge.reverse
                            ? 'Mutual mentions'
                            : edge.forward
                              ? 'Text mention'
                              : 'Cross-paper link'
                    }}
                </span>
                <span class="pair-depth">
                    {{ edge.previous.depth }} {{ edge.previous.depth === 1 ? 'step' : 'steps' }}
                    from start
                </span>
            </a>
        </details>
    </div>
</template>

<style scoped>
.path-chart {
    font-size: 14px;
    line-height: 1.45;
}
.chart-tools,
.chart-mode,
.chart-legend,
.chart-legend span,
.preview-row > div,
.level {
    display: flex;
    align-items: center;
}
.chart-tools {
    justify-content: space-between;
    gap: 10px;
    flex-wrap: wrap;
    margin-bottom: 12px;
}
.chart-mode {
    padding: 3px;
    border-radius: 8px;
    border: 1px solid var(--line);
    gap: 2px;
}
.chart-mode button {
    border: none;
    color: var(--green);
    font-weight: 600;
    padding: 4px 10px;
    min-height: 35px;
    font-size: 13px;
}
.chart-mode button[aria-pressed='true'] {
    background: var(--green);
    color: white;
}
.chart-legend {
    flex-wrap: wrap;
    gap: 4px 14px;
    font-size: 13px;
    color: var(--muted);
}
.chart-legend span,
.level {
    gap: 6px;
}
.chart-legend svg {
    width: 24px;
}
svg path {
    fill: none;
    stroke-linejoin: round;
}
.chart-legend path,
.route {
    stroke: #286655;
    stroke-width: 2.4;
}
.branch {
    stroke: #778b88;
    stroke-width: 1.6;
}
.route.traced {
    stroke-width: 3.5;
}
.shared {
    stroke-dasharray: 6 4;
}
.shared.route,
.chart-legend [stroke-dasharray] {
    stroke: #96601b;
}
.diagram-pan {
    display: flex;
    align-items: center;
    justify-content: space-between;
    border: 1px solid #cbd8d1;
    border-radius: 10px 10px 0 0;
    border-bottom: none;
    background: #f2f7f4;
}
.diagram-pan button {
    display: flex;
    justify-content: center;
    align-items: center;
    gap: 6px;
    color: var(--green);
    border: 0;
    background: transparent;
    min-width: 44px;
    min-height: 40px;
    padding: 3px 8px;
    font:
        600 13px system-ui,
        sans-serif;
}
.diagram-pan button[aria-disabled='true'] {
    color: #819289;
    cursor: default;
}
.diagram-pan button[aria-disabled='false']:hover,
.diagram-pan button:not([aria-disabled]):hover {
    background: #dfeee6;
}
.diagram-pan svg {
    fill: none;
    stroke: currentColor;
    stroke-width: 1.6;
    width: 18px;
}
.diagram-pan + .drawing {
    border-radius: 0;
}
.drawing {
    overflow-x: auto;
    overscroll-behavior-inline: contain;
    background-color: #f8faf9;
    background-image: radial-gradient(#5689792b 0.85px, transparent 0.85px);
    background-size: 16px 16px;
    border: 1px solid #cbd8d1;
    border-radius: 10px 10px 0 0;
}
.plot {
    position: relative;
    margin-inline: auto;
}
.plot svg {
    display: block;
    width: 100%;
    height: 100%;
}
.distance,
.step-marker,
.stop {
    position: absolute;
    white-space: nowrap;
    transform: translate(-50%, -50%);
}
.step-marker {
    display: grid;
    place-items: center;
    width: 38px;
    height: 38px;
    padding: 0;
    border: 0;
    border-radius: 50%;
    background: transparent;
    scroll-margin-block: 72px 12px;
    scroll-margin-inline: 6px;
}
.step-marker span {
    display: grid;
    place-items: center;
    width: 21px;
    height: 21px;
    border-radius: 50%;
    background: #286655;
    color: white;
    font:
        650 12px system-ui,
        sans-serif;
}
.step-marker.cross span {
    background: #88500f;
}
.step-marker.traced span,
.step-marker:focus-visible span {
    background: #1d557e;
    outline: 3px solid #24659045;
}
.step-marker:focus-visible {
    outline: 2px solid #184872;
    outline-offset: -3px;
}
.distance {
    font-size: 13px;
    color: #4a6157;
    font-weight: 600;
}
.stop {
    background: #fff;
    border: 1px solid #7f968b;
    box-shadow: 0 2px 3px #193e2d0c;
    font:
        650 14px ui-monospace,
        monospace;
    color: #29483d;
    border-radius: 7px;
    padding: 0;
    display: flex;
    align-items: center;
    justify-content: center;
    gap: 8px;
    scroll-margin-block: 72px 12px;
    scroll-margin-inline: 8px;
}
.stop.active {
    border: 2px solid var(--green);
    background: #edf7f1;
    color: #133d2b;
}
.stop.endpoint {
    background: #235744;
    color: white;
}
.stop.preview {
    box-shadow: 0 0 0 3px #d89332;
}
.stop:focus-visible {
    outline: 2px solid #184872;
    outline-offset: 3px;
}
.stop.paired {
    outline: 2px solid #246590;
    outline-offset: 2px;
}
.other-links {
    margin-top: 12px;
    color: var(--muted);
}
.other-links summary {
    padding-block: 5px;
    color: var(--green);
    font-weight: 600;
}
.other-links p {
    margin: 4px 0 8px;
}
.other-links a {
    display: grid;
    grid-template-columns: 164px 1fr auto;
    align-items: center;
    gap: 2px 8px;
    border-top: 1px solid var(--line);
    padding: 9px 6px;
    min-height: 42px;
    text-decoration: none;
}
.other-links a.traced {
    background: #edf5fb;
}
.other-links b {
    font:
        650 14px ui-monospace,
        monospace;
    text-decoration: underline;
}
.pair-depth {
    color: var(--muted);
    font-size: 13px;
}
@media (max-width: 530px) {
    .other-links a {
        grid-template-columns: 1fr auto;
    }
    .pair-depth {
        grid-column: 2;
        grid-row: 1;
    }
}
i {
    display: inline-block;
    width: 13px;
    height: 13px;
    border: 1px solid #668773;
    border-radius: 3px;
    background: var(--cell);
    flex-shrink: 0;
}
i.numerical {
    border-radius: 50%;
}
[data-status='fixed'] i {
    border-bottom: 3px double #235744;
}
.endpoint i {
    outline: 1px solid #fff;
}
.stop.small {
    gap: 4px;
    font-size: 12px;
    letter-spacing: -0.04em;
}
.stop.small i {
    width: 11px;
    height: 11px;
}
.stop small {
    font:
        500 12px system-ui,
        sans-serif;
    overflow: hidden;
    text-overflow: ellipsis;
    max-width: 56%;
}
.stop span {
    display: flex;
    align-items: center;
    gap: inherit;
}
.stacked .stop {
    flex-direction: column;
    gap: 2px;
}
.stacked .stop span {
    gap: 7px;
}
.stacked .stop small {
    max-width: calc(100% - 6px);
}
.preview-text {
    display: grid;
    grid-template-columns: minmax(0, 1fr);
    padding: 14px 16px;
    border: 1px solid #cbd8d1;
    border-top: none;
    border-radius: 0 0 10px 10px;
    min-height: 105px;
}
.preview-row {
    grid-area: 1 / 1;
}
.preview-row[aria-hidden='true'] {
    visibility: hidden;
}
.preview-row > div {
    flex-wrap: wrap;
    color: var(--muted);
    gap: 7px 12px;
    font-size: 13px;
    margin-bottom: 7px;
}
.preview-text b {
    font:
        650 14px ui-monospace,
        monospace;
    color: var(--green);
}
.pair-text b {
    color: #1d557e;
}
.level {
    margin-left: auto;
}
.preview-row > span {
    font:
        500 18px/1.26 Georgia,
        serif;
    color: #1c312b;
}
.instructions {
    margin: 10px 0 0;
    font-size: 13px;
    color: var(--muted);
}
@media (max-width: 540px) {
    .preview-text {
        padding: 10px 12px;
        min-height: 0;
    }
    .level {
        margin-left: 0;
    }
    .chart-legend {
        gap: 6px 12px;
    }
    .chart-legend svg {
        width: 21px;
    }
    .chart-mode {
        width: 100%;
    }
    .chart-mode button {
        flex: 1;
        padding-inline: 4px;
        min-height: 38px;
    }
}
</style>
