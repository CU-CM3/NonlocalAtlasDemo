<script setup>
import { computed, nextTick, onBeforeUnmount, onMounted, ref, shallowRef, watch } from 'vue';
import { searchCatalog } from '../catalog.js';
import { safeExternalUrl } from '../reading.js';
import { paperGroupLayout, paperGroupName, paperGroupTones } from '../paper-groups.js';
import { groupReading } from '../paper-group-connections.js';
import { mountNetwork } from '../paper-network.js';
import {
    connectionName,
    importanceLevels,
    importanceText,
    paperConnections,
    relationTypes,
    relationWidth,
} from '../paper-relations.js';

const props = defineProps( {
    data: { type: Object, required: true },
    query: { type: String, default: '' },
    browsing: Boolean,
    checksFor: Function,
    matchCounts: Map,
    secondary: { type: Boolean, default: true },
    memory: { type: Object, required: true },
} );
const emit = defineEmits( [ 'open-paper', 'open-connection', 'open-group', 'set-scope', 'count' ] );
const root = ref( null );
// The browser needs only the paper buttons to measure the first view.
const level = ref( import.meta.env.SSR ? 'full' : 'dots' );
const dots = computed( () => level.value === 'dots' );
const detailed = computed( () => level.value === 'full' || level.value === 'titles' );
const drawEdges = ref( import.meta.env.SSR );
const bundles = shallowRef( [] );
const highlighted = shallowRef( null );
const previewStyle = shallowRef( {} );
const touchPreview = shallowRef( null );
const openPreviewButton = ref( null );
const previewAtBottom = ref( true );
let lastPointerType;

function dismissPreview( returnFocus = false ) {
    const button = touchPreview.value?.button;
    touchPreview.value = null;
    if ( returnFocus ) button?.focus( { preventScroll: true } );
}

function pressMap( event ) {
    lastPointerType = event.pointerType;
    if ( !event.target.closest( '.dot-preview' ) ) dismissPreview();
}

async function selectPaper( paper, event ) {
    // Some touch browsers send a MouseEvent for click after a touch pointerup.
    if ( !dots.value || !event.detail || ( event.pointerType || lastPointerType ) !== 'touch' )
        return openPaper( paper, event );
    const button = event.currentTarget;
    const box = root.value.getBoundingClientRect();
    previewAtBottom.value = event.clientY < box.top + box.height / 2;
    touchPreview.value = { paper, button };
    canvas.hoverPaper( null );
    await nextTick();
    openPreviewButton.value?.focus( { preventScroll: true } );
}

function openPreview() {
    const { paper, button } = touchPreview.value;
    dismissPreview();
    emit( 'open-paper', paper.id, undefined, button );
}

function linkCount( bundle ) {
    const count = bundle.links.length;
    return `${count} ${count === 1 ? 'link' : 'links'}`;
}

function describeBundle( bundle ) {
    return `${linkCount( bundle )} between “${bundle.first}” and “${bundle.second}”. ${bundle.reading.title}`;
}

function previewBundle( bundle, event ) {
    if ( event.pointerType === 'touch' || highlighted.value === bundle ) return;
    const box = root.value.getBoundingClientRect();
    const badge = event.currentTarget.querySelector( '.group-link-count' ).getBoundingClientRect();
    const x = ( event.clientX ?? badge.left + badge.width / 2 ) - box.left;
    const y = ( event.clientY ?? badge.top + badge.height / 2 ) - box.top;
    const below = y < box.height / 2;
    previewStyle.value = {
        left: Math.max( 8, Math.min( x - 180, box.width - 376 ) ) + 'px',
        [ below ? 'top' : 'bottom' ]: ( below ? y : box.height - y ) + 18 + 'px',
    };
    highlighted.value = bundle;
}

function inspectBundle( bundle, trigger ) {
    highlighted.value = null;
    emit( 'open-group', bundle, enabled.value, trigger );
}

const enabled = ref( new Set( props.memory.enabled ?? Object.keys( relationTypes ) ) );
const coreCount = computed( () => props.data.papers.filter( ( p ) => p.tier === 'core' ).length );
const citationCount = computed( () => props.data.edges.filter( ( e ) => e.kind === 'cites' ).length );
const papers = computed( () => {
    const search = props.query.trim().toLowerCase();
    return props.data.papers.filter( ( paper ) => {
        if ( !props.secondary && paper.tier !== 'core' ) return false;
        if ( !search ) return true;
        const fields = [
            paper.id,
            paper.title,
            paper.shortTitle,
            paper.mapLabel,
            paperGroupName( paper ),
            paper.doi,
            ...paper.authors,
            ...( paper.keywords || [] ),
        ];
        return fields.join( ' ' ).toLowerCase().includes( search );
    } );
} );
const byId = computed( () => new Map( papers.value.map( ( paper ) => [ paper.id, paper ] ) ) );
const tones = computed( () => paperGroupTones( props.data.papers ) );
const browseInput = ref( null );
const browseQuery = ref( '' );
const browseTerm = computed( () => browseQuery.value.trim().toLowerCase() );
const checkedOnly = ref( false );
function matchLabel( id ) {
    const count = props.matchCounts.get( id ) || 0;
    return count === 1 ? '1 matching result' : count + ' matching results';
}
// Search within the current scope without changing the map or its camera.
const browseIndex = computed( () =>
    papers.value
        .filter( ( paper ) => !props.matchCounts || props.matchCounts.has( paper.id ) )
        .map( ( paper ) => ( {
            ...paper,
            checked: !!props.checksFor?.( paper ).length,
            keywords: [
                paper.id,
                paper.shortTitle,
                paper.mapLabel,
                paperGroupName( paper ),
                ...( paper.keywords || [] ),
            ],
        } ) ),
);
const matches = computed( () => {
    const query = browseTerm.value;
    if ( !query ) return browseIndex.value;
    const exact = browseIndex.value.find( ( paper ) => paper.id.toLowerCase() === query );
    return exact ? [ exact ] : searchCatalog( browseIndex.value, query );
} );
const checkedMatches = computed( () => matches.value.filter( ( paper ) => paper.checked ) );
const browsePapers = computed( () => ( checkedOnly.value ? checkedMatches.value : matches.value ) );
const browseGroups = computed( () => {
    if ( !props.matchCounts && !checkedOnly.value && !browseTerm.value ) return groups.value;
    const ids = new Set( browsePapers.value.map( ( paper ) => paper.id ) );
    return groups.value
        .map( ( group ) => ( { ...group, papers: group.papers.filter( ( paper ) => ids.has( paper.id ) ) } ) )
        .filter( ( group ) => group.papers.length );
} );
const groups = computed( () =>
    paperGroupLayout( props.data.papers )
        .groups.map( ( group ) => ( {
            name: group.name,
            papers: group.paperIds.map( ( id ) => byId.value.get( id ) ).filter( Boolean ),
        } ) )
        .filter( ( group ) => group.papers.length ),
);
const connections = computed( () =>
    paperConnections( props.data ).filter(
        ( link ) => byId.value.has( link.from ) && byId.value.has( link.to ),
    ),
);

let canvas;
function mountCanvas() {
    dismissPreview();
    canvas?.dispose();
    canvas = mountNetwork( root.value, props.data, props.memory, {
        openConnection: ( connection, trigger ) => emit( 'open-connection', connection, trigger ),
        showCards( nextLevel ) {
            if ( nextLevel !== 'dots' ) dismissPreview();
            level.value = nextLevel;
        },
        showPaperLinks( visible ) {
            drawEdges.value = visible;
        },
        showGroupLinks( routes ) {
            bundles.value = routes.map( ( route ) => ( {
                ...route,
                reading: groupReading( route.links, props.data.groupNotes, byId.value ),
            } ) );
            highlighted.value = null;
        },
        enabled: enabled.value,
    } );
    emit( 'count', papers.value.length );
}

function toggleType( type ) {
    const types = enabled.value;
    if ( types.has( type ) ) types.delete( type );
    else types.add( type );
    props.memory.enabled = [ ...types ];
    canvas.refreshFilters();
}

function locate( id, control ) {
    if ( !id ) return;
    control.closest( 'dialog' )?.close();
    canvas.locatePaper( id );
}
defineExpose( { locatePaper: ( id ) => canvas.locatePaper( id ) } );

function clearBrowse() {
    browseQuery.value = '';
    checkedOnly.value = false;
    browseInput.value.focus();
}

function selectMatch( event ) {
    if ( !browsePapers.value.length ) return;
    if ( browsePapers.value.length === 1 )
        return locate( browsePapers.value[ 0 ].id, event.currentTarget );
    const firstGroup = event.currentTarget.closest( '.paper-results' ).querySelector( 'details' );
    firstGroup.open = true;
    firstGroup.querySelector( '.paper-result' ).focus();
}

function openPaper( paper, event ) {
    emit( 'open-paper', paper.id, undefined, event.currentTarget );
}

onMounted( mountCanvas );
watch(
    drawEdges,
    ( visible ) => {
        if ( visible ) canvas.refreshEdges();
    },
    { flush: 'post' },
);
watch( [ () => props.data, () => props.query, () => props.secondary ], mountCanvas, { flush: 'post' } );
onBeforeUnmount( () => canvas?.dispose() );
</script>

<template>
    <section
        ref="root"
        class="network-shell"
        aria-labelledby="network-heading"
        @pointerdown.capture="pressMap"
        @keydown.esc="touchPreview && dismissPreview( true )"
    >
        <h1 id="network-heading" class="sr-only">{{ data.title }}</h1>
        <Teleport to="#network-guide">
            <div v-if="browsing" class="paper-results">
                <form role="search" aria-label="Mapped papers" @submit.prevent="selectMatch">
                    <input
                        ref="browseInput"
                        v-model="browseQuery"
                        id="map-paper-search"
                        type="search"
                        autocomplete="off"
                        aria-label="Search mapped papers"
                        placeholder="Title, author, ID, DOI, or group"
                    />
                    <label
                        v-if="checkedOnly || browseIndex.some( ( paper ) => paper.checked )"
                        class="checks-filter"
                    >
                        <input type="checkbox" v-model="checkedOnly" />
                        With external checks ({{ checkedMatches.length }})
                    </label>
                    <div class="browse-summary">
                        <span role="status">
                            {{ browsePapers.length }} of {{ browseIndex.length }}
                            {{ browseIndex.length === 1 ? 'paper' : 'papers' }}
                        </span>
                        <button
                            v-if="browseQuery || checkedOnly"
                            type="button"
                            aria-label="Clear search and filters"
                            @click="clearBrowse"
                        >
                            Clear
                        </button>
                    </div>
                </form>
                <p v-if="matchCounts?.size === 0" class="browse-empty">
                    No papers match. Select Results to change the filters.
                </p>
                <p v-else-if="!browseGroups.length" class="browse-empty">
                    No papers match. Try fewer terms or clear the filters.
                </p>
                <details
                    v-for="group in browseGroups"
                    :key="group.name"
                    :data-tone="tones.get( group.name )"
                    :open="
                        !!matchCounts || browseGroups.length === 1 || !!browseTerm || checkedOnly
                    "
                >
                    <summary>
                        <span>{{ group.name }}</span>
                        <small>{{ group.papers.length }}</small>
                    </summary>
                    <button
                        v-for="paper in group.papers"
                        :key="paper.id"
                        class="paper-result"
                        type="button"
                        :title="paper.title"
                        @click="locate( paper.id, $event.currentTarget )"
                    >
                        <span>
                            {{ paper.year }}
                            <template v-if="browseTerm">
                                <br />
                                {{ paper.id }}
                            </template>
                        </span>
                        <span>
                            {{ browseTerm ? paper.title : paper.shortTitle }}
                            <small v-if="matchCounts">{{ matchLabel( paper.id ) }}</small>
                            <small v-if="browseTerm">{{ paper.authors.join( ' · ' ) }}</small>
                        </span>
                        <span aria-hidden="true">↗</span>
                    </button>
                </details>
            </div>
            <div v-else class="network-guide-content">
                <p v-if="matchCounts">
                    A square marks each matching dot. Select the paper count to browse the matching
                    papers. Open a highlighted paper to see the matching results. Select Clear to
                    restore your map.
                </p>
                <div class="network-selects">
                    <label v-if="!matchCounts">
                        Paper scope
                        <select
                            class="paper-scope"
                            :value="secondary ? 'all' : 'core'"
                            @change="emit( 'set-scope', $event.target.value === 'all' )"
                        >
                            <option value="core">Core ({{ coreCount }})</option>
                            <option value="all">All ({{ data.papers.length }})</option>
                        </select>
                    </label>
                    <label>
                        Locate a paper
                        <select
                            class="paper-locator"
                            @change="
                                locate( $event.target.value, $event.currentTarget );
                                $event.target.value = '';
                            "
                        >
                            <option value="">Choose a paper</option>
                            <option v-for="paper in papers" :key="paper.id" :value="paper.id">
                                {{ paper.tier === 'secondary' ? 'Related' : 'Core' }} ·
                                {{ paper.year }} · {{ paper.shortTitle }}
                            </option>
                        </select>
                    </label>
                </div>
                <h3>Explore the map</h3>
                <p>
                    The atlas includes {{ data.papers.length }}
                    {{ data.papers.length === 1 ? 'paper' : 'papers' }} and {{ citationCount }}
                    {{ citationCount === 1 ? 'citation' : 'citations' }}. Each group contains papers
                    from one research area. Each area has its own color. Core papers have a thicker
                    border in the overview.
                </p>
                <p v-if="data.scope?.originalPaperIds">{{ data.scope.note }}</p>
                <ul>
                    <li>
                        Select Dots to see one dot per paper. A ring marks a core paper. Hover over
                        a dot or focus it to read the title. On a touchscreen, tap a dot to preview
                        the paper. Select Open paper to read it. Select Cards to return. The map
                        also shows dots at 18% zoom or less.
                    </li>
                    <li>
                        At 40% zoom or less, each number counts the links between two groups. Hover
                        over a line to see how the research areas connect. Select the number to read
                        the explanation and check the sources.
                    </li>
                    <li>
                        Select the paper count to browse the map by group. Find papers searches the
                        rest of the NonlocalAtlas catalog. Find results searches statements,
                        assumptions, and reviews on the map.
                    </li>
                    <li>Zoom in to see full titles, authors, and keywords.</li>
                    <li>Select a group title to fold or expand its papers.</li>
                    <li>Select a paper to read its conclusions, results, and citations.</li>
                    <li>
                        Open External checks to see which projects examined the paper. Only Atlas
                        checks set result confidence.
                    </li>
                    <li>
                        Select a result. Open Research agent tools to prepare a task with its
                        sources and assumptions.
                    </li>
                    <li>
                        At 80% zoom or more, use DOI to open a paper or Connections to see its
                        links.
                    </li>
                    <li>Select a line to inspect its sources.</li>
                    <li>Drag the canvas to move it. Pinch or use + and − to zoom.</li>
                    <li>
                        With keyboard focus on the canvas, use the arrow keys to move. Press Home to
                        fit the visible papers.
                    </li>
                </ul>
                <h3>Connection types</h3>
                <p>Select a type to hide or show its lines.</p>
                <div class="network-legend" role="group" aria-label="Filter connection types">
                    <button
                        v-for="( relation, type ) in relationTypes"
                        :key="type"
                        type="button"
                        :data-relation-type="type"
                        :aria-pressed="enabled.has( type )"
                        :title="relation.description"
                        :style="{ '--relation-color': relation.color }"
                        @click="toggleType( type )"
                    >
                        <i aria-hidden="true"></i>
                        {{ relation.label }}
                    </button>
                </div>
                <details class="line-key">
                    <summary>Connection legend</summary>
                    <dl>
                        <template v-for="( relation, type ) in relationTypes" :key="type">
                            <dt>{{ relation.label }}</dt>
                            <dd>{{ relation.description }}</dd>
                        </template>
                    </dl>
                    <h3>Line width</h3>
                    <p>
                        Thicker group lines indicate more links. For individual papers, thicker
                        lines indicate higher importance.
                    </p>
                    <p v-for="( level, i ) in importanceLevels" :key="level.key" class="line-key-row">
                        <svg viewBox="0 0 64 16" aria-hidden="true">
                            <path
                                d="M3 8H61"
                                fill="none"
                                stroke="currentColor"
                                :stroke-width="level.width"
                                vector-effect="non-scaling-stroke"
                            />
                        </svg>
                        <span>{{ i + 1 }} · {{ level.label }}</span>
                    </p>
                </details>
            </div>
        </Teleport>
        <span v-if="dots && papers.length" class="dot-key" :class="{ 'match-key': matchCounts }">
            <span v-if="matchCounts">Match</span>
            <span v-else>
                Core
                <span>paper</span>
            </span>
        </span>
        <div class="network-controls" role="group" aria-label="Map controls">
            <button
                data-net-action="out"
                aria-label="Zoom out"
                title="Zoom out"
                @click="canvas.zoomAt( 1 / 1.2 )"
            >
                −
            </button>
            <output
                class="network-scale"
                :aria-label="dots ? 'Zoom level, dot view' : 'Zoom level'"
            ></output>
            <button
                data-net-action="in"
                aria-label="Zoom in"
                title="Zoom in"
                @click="canvas.zoomAt( 1.2 )"
            >
                +
            </button>
            <button data-net-action="fit" @click="canvas.toggleOverview()">Fit all</button>
            <button
                data-net-action="dots"
                :title="dots ? 'Show paper cards' : 'Show all papers as dots'"
                @click="canvas.toggleDots()"
            >
                {{ dots ? 'Cards' : 'Dots' }}
            </button>
            <button data-net-action="clear" hidden @click="canvas.clearFocus()">Clear focus</button>
        </div>
        <div
            class="network-viewport"
            :data-query="query"
            tabindex="0"
            role="region"
            aria-label="Paper canvas. Use the arrow keys to pan and plus or minus to zoom."
        >
            <div class="network-world">
                <svg
                    class="network-lines"
                    width="100%"
                    height="100%"
                    role="group"
                    :aria-label="
                        bundles.length ? 'Connections between groups' : 'Connections between papers'
                    "
                >
                    <defs>
                        <clipPath id="network-label-gaps"><path clip-rule="evenodd" /></clipPath>
                    </defs>
                    <g
                        class="paper-group-frames"
                        clip-path="url(#network-label-gaps)"
                        aria-hidden="true"
                    ></g>
                    <g
                        v-for="bundle in bundles"
                        :key="'group-' + bundle.key"
                        class="group-link"
                        :class="{ muted: highlighted && highlighted !== bundle }"
                        :data-group-edge="bundle.key"
                        role="button"
                        tabindex="0"
                        :aria-label="describeBundle( bundle )"
                        @pointermove="previewBundle( bundle, $event )"
                        @pointerleave="highlighted = null"
                        @focus="previewBundle( bundle, $event )"
                        @blur="highlighted = null"
                        @keydown.esc="highlighted = null"
                        @click="inspectBundle( bundle, $event.currentTarget )"
                        @keydown.enter.prevent="inspectBundle( bundle, $event.currentTarget )"
                        @keydown.space.prevent="inspectBundle( bundle, $event.currentTarget )"
                    >
                        <path class="group-wire" :d="bundle.d" :stroke-width="bundle.width" />
                        <path class="network-hit" :d="bundle.d" />
                        <g class="group-link-count" :transform="bundle.badge">
                            <path class="group-count-target" d="M-16 -16h32v32h-32z" />
                            <circle r="10" />
                            <text text-anchor="middle" dy=".35em">{{ bundle.links.length }}</text>
                        </g>
                    </g>
                    <g
                        v-for="link in drawEdges ? connections : []"
                        :key="link.id"
                        class="network-edge"
                        :data-edge="link.id"
                        :data-type="link.type"
                        :data-from="link.from"
                        :data-to="link.to"
                        :style="{ '--relation-color': relationTypes[ link.type ].color }"
                    >
                        <path class="network-wire" :stroke-width="relationWidth( link )" />
                        <path class="network-arrow" aria-hidden="true" />
                        <path
                            class="network-hit"
                            tabindex="0"
                            role="button"
                            :aria-label="
                                [
                                    connectionName( link, byId ),
                                    relationTypes[ link.type ].label,
                                    importanceText( link ),
                                ].join( ' · ' )
                            "
                        />
                    </g>
                </svg>
                <section
                    v-for="( group, i ) in groups"
                    :key="group.name"
                    class="paper-group"
                    :data-linked="
                        highlighted && [ highlighted.first, highlighted.second ].includes( group.name )
                    "
                    :data-group="group.name"
                    :data-tone="tones.get( group.name )"
                    :aria-labelledby="'group-title-' + i"
                >
                    <h2 class="paper-group-heading">
                        <button
                            type="button"
                            aria-expanded="true"
                            :aria-controls="'group-papers-' + i"
                            @click="canvas.toggleGroup( group.name )"
                        >
                            <span :id="'group-title-' + i">{{ group.name }}</span>
                            <span class="group-count">
                                {{ group.papers.length }}
                                {{ group.papers.length === 1 ? 'paper' : 'papers' }}
                            </span>
                        </button>
                    </h2>
                    <div class="group-papers" :id="'group-papers-' + i">
                        <article
                            v-for="paper in group.papers"
                            :key="paper.id"
                            class="network-card"
                            :class="paper.tier"
                            :aria-labelledby="'map-paper-' + paper.id"
                            :id="'deck-' + paper.id"
                            :data-paper="paper.id"
                            :data-matches="matchCounts ? matchCounts.get( paper.id ) || 0 : undefined"
                            @pointerenter="
                                $event.pointerType !== 'touch' && canvas.hoverPaper( paper.id )
                            "
                            @pointerleave="canvas.hoverPaper( null )"
                            @focusin="!touchPreview && canvas.hoverPaper( paper.id )"
                            @focusout="
                                !$event.currentTarget.contains( $event.relatedTarget ) &&
                                canvas.hoverPaper( null )
                            "
                        >
                            <header v-if="!dots">
                                <span>
                                    {{ paper.year }}
                                    <template v-if="detailed && matchCounts?.has( paper.id )">
                                        · {{ matchLabel( paper.id ) }}
                                    </template>
                                </span>
                                <button
                                    v-if="detailed"
                                    class="expand-button"
                                    :data-expand-paper="paper.id"
                                    title="Open paper page"
                                    :aria-label="'Open paper page for ' + paper.shortTitle"
                                    @click="openPaper( paper, $event )"
                                >
                                    <svg viewBox="0 0 24 24" aria-hidden="true">
                                        <path d="M3 12h18M8 7l-5 5 5 5M16 7l5 5-5 5" />
                                    </svg>
                                </button>
                            </header>
                            <h3 class="network-card-heading">
                                <button
                                    :id="'map-paper-' + paper.id"
                                    class="network-title"
                                    :data-read-paper="paper.id"
                                    :title="dots ? undefined : paper.title"
                                    :aria-label="
                                        matchCounts
                                            ? paper.title + ' · ' + matchLabel( paper.id )
                                            : paper.title
                                    "
                                    :data-previewed="
                                        touchPreview?.paper.id === paper.id || undefined
                                    "
                                    @click="selectPaper( paper, $event )"
                                >
                                    <span v-if="detailed" class="paper-full-title">
                                        {{ paper.title }}
                                    </span>
                                    <span v-if="!dots" class="paper-map-label">
                                        {{ paper.mapLabel || paper.shortTitle }}
                                    </span>
                                </button>
                            </h3>
                            <p v-if="detailed" class="network-authors">
                                {{ paper.authors.join( ' · ' ) }}
                            </p>
                            <ul v-if="detailed" class="network-keywords">
                                <li v-for="( word, k ) in paper.keywords" :key="k">{{ word }}</li>
                            </ul>
                            <footer v-if="level === 'full'">
                                <a
                                    v-if="safeExternalUrl( paper.url )"
                                    :href="safeExternalUrl( paper.url )"
                                    target="_blank"
                                    rel="noopener"
                                    :aria-label="'Open DOI for ' + paper.shortTitle"
                                >
                                    DOI
                                </a>
                                <button
                                    :data-focus-paper="paper.id"
                                    :aria-label="'Connections for ' + paper.shortTitle"
                                    :aria-pressed="memory.focus === paper.id"
                                    @click="canvas.setFocus( paper.id )"
                                >
                                    Connections
                                </button>
                            </footer>
                        </article>
                    </div>
                </section>
            </div>
        </div>
        <p v-if="matchCounts?.size === 0" class="network-empty" role="status">
            No papers match. Select Results to change the filters.
        </p>
        <p v-else-if="!papers.length" class="network-empty">
            {{
                !data.papers.length
                    ? 'This atlas contains no public papers.'
                    : secondary
                      ? 'No papers match. Try another keyword.'
                      : 'No papers match. Try another keyword or include related papers.'
            }}
        </p>
        <div class="network-tooltip" role="tooltip" hidden></div>
        <aside
            v-if="touchPreview"
            class="dot-preview"
            :class="{ 'at-bottom': previewAtBottom }"
            :data-tone="tones.get( paperGroupName( touchPreview.paper ) )"
            aria-labelledby="dot-preview-title"
        >
            <p>
                {{ touchPreview.paper.year }} · {{ paperGroupName( touchPreview.paper ) }}
                <template v-if="matchCounts">· {{ matchLabel( touchPreview.paper.id ) }}</template>
            </p>
            <h2 id="dot-preview-title">{{ touchPreview.paper.title }}</h2>
            <div>
                <button ref="openPreviewButton" type="button" @click="openPreview">
                    Open paper
                </button>
                <button type="button" @click="dismissPreview( true )">Dismiss</button>
            </div>
        </aside>
        <aside v-if="highlighted" class="group-preview" :style="previewStyle" role="tooltip">
            <strong>{{ highlighted.reading.title }}</strong>
            <p>{{ highlighted.reading.summary }}</p>
        </aside>
    </section>
</template>
