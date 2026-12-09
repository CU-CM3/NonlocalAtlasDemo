<script setup>
import { computed, onBeforeUnmount, onMounted, ref, watch } from 'vue';
import { safeExternalUrl } from '../reading.js';
import { paperGroupLayout, paperGroupName } from '../paper-groups.js';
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
    secondary: { type: Boolean, default: true },
    memory: { type: Object, required: true },
} );
const emit = defineEmits( [ 'open-paper', 'open-connection', 'set-scope', 'count' ] );
const root = ref( null );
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
            paperGroupName( paper ),
            paper.doi,
            ...paper.authors,
            ...( paper.keywords || [] ),
        ];
        return fields.join( ' ' ).toLowerCase().includes( search );
    } );
} );
const byId = computed( () => new Map( papers.value.map( ( paper ) => [ paper.id, paper ] ) ) );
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
    canvas?.dispose();
    canvas = mountNetwork( root.value, props.data, props.memory, {
        openConnection: ( connection, trigger ) => emit( 'open-connection', connection, trigger ),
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

function locate( event ) {
    const input = event.currentTarget;
    const id = input.value;
    if ( !id ) return;
    input.value = '';
    input.closest( 'dialog' )?.close();
    canvas.locatePaper( id );
}

function openPaper( paper, event ) {
    emit( 'open-paper', paper.id, undefined, event.currentTarget );
}

onMounted( mountCanvas );
watch( [ () => props.data, () => props.query, () => props.secondary ], mountCanvas, { flush: 'post' } );
onBeforeUnmount( () => canvas?.dispose() );
</script>

<template>
    <section ref="root" class="network-shell" aria-labelledby="network-heading">
        <h1 id="network-heading" class="sr-only">{{ data.title }}</h1>
        <Teleport to="#network-guide">
            <div class="network-guide-content">
                <div class="network-selects">
                    <label>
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
                        <select class="paper-locator" @change="locate">
                            <option value="">Choose a paper</option>
                            <option v-for="paper in papers" :key="paper.id" :value="paper.id">
                                {{ paper.tier === 'secondary' ? 'Related' : 'Core' }} ·
                                {{ paper.id }} · {{ paper.shortTitle }}
                            </option>
                        </select>
                    </label>
                </div>
                <h3>Explore the map</h3>
                <p>
                    The atlas includes {{ data.papers.length }}
                    {{ data.papers.length === 1 ? 'paper' : 'papers' }} and {{ citationCount }}
                    {{ citationCount === 1 ? 'citation' : 'citations' }}. Each group contains papers
                    from one research area. Core papers have a thicker green border in the overview.
                </p>
                <ul>
                    <li>Select a group title to fold or expand its papers.</li>
                    <li>Select a paper title to read its results and evidence.</li>
                    <li>Select Connections on a paper to see its links.</li>
                    <li>Select a line to inspect its sources.</li>
                    <li>Drag the canvas to move it. Use + or − to zoom.</li>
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
                    <p>A higher importance score gives the connection a thicker line.</p>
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
        <div class="network-controls" role="group" aria-label="Map controls">
            <button
                data-net-action="out"
                aria-label="Zoom out"
                title="Zoom out"
                @click="canvas.zoomAt( 1 / 1.2 )"
            >
                −
            </button>
            <output class="network-scale" aria-label="Zoom level"></output>
            <button
                data-net-action="in"
                aria-label="Zoom in"
                title="Zoom in"
                @click="canvas.zoomAt( 1.2 )"
            >
                +
            </button>
            <button data-net-action="fit" @click="canvas.toggleOverview()">Fit all</button>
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
                    aria-label="Connections between papers"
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
                        v-for="link in connections"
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
                                    connectionName( link ),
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
                    :data-group="group.name"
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
                            @pointerenter="canvas.hoverPaper( paper.id )"
                            @pointerleave="canvas.hoverPaper( null )"
                            @focusin="canvas.hoverPaper( paper.id )"
                            @focusout="
                                !$event.currentTarget.contains( $event.relatedTarget ) &&
                                canvas.hoverPaper( null )
                            "
                        >
                            <header>
                                <span>
                                    <b>{{ paper.id }}</b>
                                    <span>{{ paper.year }}</span>
                                </span>
                                <button
                                    class="expand-button"
                                    :data-expand-paper="paper.id"
                                    title="Open the three reading views"
                                    :aria-label="'Open ' + paper.id + ' in three reading views'"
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
                                    :title="paper.title"
                                    @click="openPaper( paper, $event )"
                                >
                                    {{ paper.title }}
                                </button>
                            </h3>
                            <p class="network-authors">{{ paper.authors.join( ' · ' ) }}</p>
                            <ul class="network-keywords">
                                <li v-for="( word, k ) in paper.keywords" :key="k">{{ word }}</li>
                            </ul>
                            <footer>
                                <a
                                    v-if="safeExternalUrl( paper.url )"
                                    :href="safeExternalUrl( paper.url )"
                                    target="_blank"
                                    rel="noopener"
                                    :aria-label="'Open DOI for ' + paper.id"
                                >
                                    DOI
                                </a>
                                <button
                                    :data-focus-paper="paper.id"
                                    :aria-label="'Connections for ' + paper.id"
                                    aria-pressed="false"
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
        <p v-if="!papers.length" class="network-empty">
            {{
                !data.papers.length
                    ? 'This atlas contains no public papers.'
                    : secondary
                      ? 'No papers match. Try another keyword.'
                      : 'No papers match. Try another keyword or include related papers.'
            }}
        </p>
        <div class="network-tooltip" role="tooltip" hidden></div>
    </section>
</template>
