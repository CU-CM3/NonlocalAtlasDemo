<script setup>
import {
    computed,
    nextTick,
    onBeforeUnmount,
    onMounted,
    ref,
    shallowReactive,
    shallowRef,
    toRefs,
    watch,
} from 'vue';
import { resultAddress, searchCatalog } from '../catalog.js';
import { PaperGalaxy, PaperSpace, SpaceGuide } from '../async-views.js';
import { galaxyHome } from '../router/index.js';
import { rich, safeExternalUrl } from '../reading.js';
import { paperGroupLayout, paperGroupName, paperGroupTones } from '../paper-groups.js';
import { groupReading } from '../paper-group-connections.js';
import { mountNetwork } from '../paper-network.js';
import { roadWidth } from '../connection-roads.js';
import ConnectionBundle from './ConnectionBundle.vue';
import SelectPapersButton from './SelectPapersButton.vue';
import SpaceSelectionBar from './SpaceSelectionBar.vue';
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
    lookupResults: Function,
    galaxyHash: String,
    fullGalaxy: Boolean,
    planetVisit: Object,
    galaxyMatches: Array,
    secondary: { type: Boolean, default: true },
    memory: { type: Object, required: true },
} );
const emit = defineEmits( [
    'open-paper',
    'open-connection',
    'open-group',
    'set-scope',
    'visible-papers',
    'browse-papers',
    'visit-galaxy',
    'galaxy-title',
    'open-page',
    'show-result',
] );
const root = ref( null );
// The canvas unmounts during a search. Keep only the map choices and
// camera data in the same per-map memory as the 2D pan and zoom.
const { in3D, spaceCamera, subgraphCamera, subgraphIds, subgraphMemory } = toRefs(
    ( props.memory.view ??= shallowReactive( {
        in3D: false,
        spaceCamera: null,
        subgraphCamera: null,
        subgraphIds: null,
        subgraphMemory: {},
    } ) ),
);
const draft = ref( null );
const inSubgraph = computed( () => !!subgraphIds.value && !draft.value );
const mapMemory = computed( () => ( inSubgraph.value ? subgraphMemory.value : props.memory ) );
const locateRequest = shallowRef( null );
// The browser needs only the paper buttons to measure the first view.
const level = ref( import.meta.env.SSR ? 'full' : 'dots' );
const overview = ref( false );
const fitLabel = computed( () => ( overview.value ? 'Return to view' : 'Fit all' ) );
const dots = computed( () => level.value === 'dots' );
const detailed = computed( () => level.value === 'full' || level.value === 'titles' );
const lineStyle = ref( props.memory.lineStyle ?? 'bundled' );
const bundled = computed( () => lineStyle.value === 'bundled' );
const lineWidths = computed( () =>
    bundled.value
        ? [ 1, 4, 16 ].map( ( count ) => ( {
              width: roadWidth( count ),
              label: count === 1 ? '1 link' : count + ' links',
          } ) )
        : importanceLevels,
);
const drawEdges = ref( import.meta.env.SSR );
const bundles = shallowRef( [] );
const roads = shallowRef( [] );
const inspected = shallowRef( null );
let roadTrigger;
const highlighted = shallowRef( null );
const highlightedLinks = computed( () => new Set( highlighted.value?.links ) );
const highlightedPapers = computed( () => {
    const item = highlighted.value;
    if ( !item || item.first ) return null;
    return new Set( item.links.flatMap( ( link ) => [ link.from, link.to ] ) );
} );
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
    if ( draft.value ) return togglePaper( paper.id );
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
    if ( bundle.type ) {
        const relation = relationTypes[ bundle.type ].label;
        if ( bundle.links.length === 1 ) {
            const link = bundle.links[ 0 ];
            return [ relation, connectionName( link, byId.value ), importanceText( link ) ].join( ' · ' );
        }
        const label = relation + ' · ' + linkCount( bundle );
        if ( !bundle.group ) return label;
        return label + ' · ' + bundle.first + ( bundle.directed ? ' → ' : ' and ' ) + bundle.second;
    }
    return `${linkCount( bundle )} between “${bundle.first}” and “${bundle.second}”. ${bundle.reading.title}`;
}

function previewLinks( road ) {
    const examples = road.links.slice( 0, 2 ).map( ( link ) => connectionName( link, byId.value ) );
    const more = road.links.length - examples.length;
    if ( more ) examples.push( `+ ${more} more` );
    return examples.join( '\n' );
}

function previewBundle( bundle, event ) {
    if (
        inspected.value ||
        draft.value ||
        event.pointerType === 'touch' ||
        highlighted.value === bundle
    )
        return;
    const box = root.value.getBoundingClientRect();
    const badge = event.currentTarget.getBoundingClientRect();
    const x = ( event.clientX ?? badge.left + badge.width / 2 ) - box.left;
    const y = Math.max(
        0,
        Math.min( box.height, ( event.clientY ?? badge.top + badge.height / 2 ) - box.top ),
    );
    const below = y < box.height / 2;
    previewStyle.value = {
        left: Math.max( 8, Math.min( x - 180, box.width - 376 ) ) + 'px',
        [ below ? 'top' : 'bottom' ]: ( below ? y : box.height - y ) + 18 + 'px',
    };
    highlighted.value = bundle;
}

function inspectBundle( bundle, trigger ) {
    highlighted.value = null;
    inspected.value = null;
    emit( 'open-group', bundle, enabled.value, trigger );
}

function inspectRoad( road, trigger ) {
    if ( draft.value ) return;
    highlighted.value = null;
    roadTrigger = trigger;
    if ( road.links.length === 1 ) return openConnection( road.links[ 0 ] );
    inspected.value = road;
}

function openConnection( link ) {
    inspected.value = null;
    emit( 'open-connection', link, roadTrigger );
}

const enabled = ref( new Set( props.memory.enabled ?? Object.keys( relationTypes ) ) );
const coreCount = computed( () => props.data.papers.filter( ( p ) => p.tier === 'core' ).length );
const citationCount = computed( () => props.data.edges.filter( ( e ) => e.kind === 'cites' ).length );
// The 3D axis and its guide use the same scale even when the map is filtered.
const years = computed( () => {
    const values = props.data.papers.map( ( paper ) => paper.year );
    return { first: Math.min( ...values ), last: Math.max( ...values ) };
} );
const scopePapers = computed( () => {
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
// Commit a snapshot only on View subgraph. Editing and canceling leave that snapshot intact.
const papers = computed( () =>
    inSubgraph.value
        ? scopePapers.value.filter( ( paper ) => subgraphIds.value.has( paper.id ) )
        : scopePapers.value,
);
const byId = computed( () => new Map( papers.value.map( ( paper ) => [ paper.id, paper ] ) ) );
watch( scopePapers, ( scope ) => {
    spaceCamera.value = null;
    const visible = new Set( scope.map( ( paper ) => paper.id ) );
    if ( draft.value ) for ( const id of draft.value ) if ( !visible.has( id ) ) draft.value.delete( id );
    if ( subgraphIds.value ) {
        const kept = new Set( [ ...subgraphIds.value ].filter( ( id ) => visible.has( id ) ) );
        subgraphIds.value = kept.size >= 2 ? kept : null;
    }
} );

function startSelection( initial = [] ) {
    dismissPreview();
    locateRequest.value = null;
    browseQuery.value = '';
    checkedOnly.value = false;
    draft.value = new Set( subgraphIds.value ?? initial );
}
function cancelSelection() {
    locateRequest.value = null;
    draft.value = null;
}
function showFullMap() {
    locateRequest.value = null;
    subgraphIds.value = null;
}
function togglePaper( id ) {
    if ( draft.value.has( id ) ) draft.value.delete( id );
    else draft.value.add( id );
}
function toggleGroup( members ) {
    const remove = members.every( ( paper ) => draft.value.has( paper.id ) );
    for ( const paper of members ) {
        if ( remove ) draft.value.delete( paper.id );
        else draft.value.add( paper.id );
    }
}
function viewSubgraph( angle ) {
    if ( draft.value.size < 2 ) return;
    locateRequest.value = null;
    subgraphIds.value = new Set( draft.value );
    subgraphMemory.value = {};
    subgraphCamera.value = angle;
    draft.value = null;
}
function saveCamera( camera, subgraph ) {
    if ( subgraph ) subgraphCamera.value = camera;
    else spaceCamera.value = camera;
}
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
const browseAddress = computed( () =>
    resultAddress(
        browseQuery.value,
        ( id ) => props.data.papers.find( ( paper ) => paper.id.toLowerCase() === id )?.id,
    ),
);
const resultHits = computed( () => {
    const { code, claimId, label } = browseAddress.value;
    if ( !code && !claimId && !label ) return;
    const byPaper = new Map();
    for ( const hit of props.lookupResults( browseAddress.value ) ) {
        const id = hit.result.paper.id;
        if ( !byPaper.has( id ) ) byPaper.set( id, [] );
        byPaper.get( id ).push( hit );
    }
    return byPaper;
} );
const matches = computed( () => {
    const query = browseTerm.value;
    if ( !query ) return browseIndex.value;
    const { paperId, text } = browseAddress.value;
    if ( paperId ) {
        const candidates = browseIndex.value.filter( ( paper ) => paper.id === paperId );
        return resultHits.value || !text ? candidates : searchCatalog( candidates, text );
    }
    if ( resultHits.value )
        return browseIndex.value.filter( ( paper ) => resultHits.value.has( paper.id ) );
    return searchCatalog( browseIndex.value, query );
} );
const checkedMatches = computed( () => matches.value.filter( ( paper ) => paper.checked ) );
const browsePapers = computed( () => ( checkedOnly.value ? checkedMatches.value : matches.value ) );
const browseResults = computed( () =>
    !draft.value && resultHits.value
        ? browsePapers.value.flatMap( ( paper ) => resultHits.value.get( paper.id ) || [] )
        : null,
);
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
const allConnections = computed( () => paperConnections( props.data ) );
const connections = computed( () =>
    allConnections.value.filter( ( link ) => byId.value.has( link.from ) && byId.value.has( link.to ) ),
);
const visibleLinks = computed( () =>
    connections.value.filter( ( link ) => enabled.value.has( link.type ) ),
);
// Both views count and draw the same links, including parallel relationships.
const selectionLinks = computed( () => {
    const chosen = draft.value;
    if ( !chosen && !inSubgraph.value ) return null;
    const links = chosen
        ? visibleLinks.value.filter( ( link ) => chosen.has( link.from ) && chosen.has( link.to ) )
        : visibleLinks.value;
    return new Set( links.map( ( link ) => link.id ) );
} );

let canvas;
// Drop old connections before drawing a narrower scope. Otherwise the labels
// for the previous frame can refer to papers the new scope has already removed.
function clearOverlays() {
    dismissPreview();
    highlighted.value = null;
    inspected.value = null;
    roads.value = [];
    bundles.value = [];
}

function mountCanvas() {
    canvas?.dispose();
    emit( 'visible-papers', papers.value );
    if ( in3D.value || props.galaxyHash ) {
        canvas = null;
        return;
    }
    canvas = mountNetwork( root.value, props.data, mapMemory.value, {
        subgraph: inSubgraph.value ? papers.value : null,
        selectionLinks: selectionLinks.value,
        getSelection: () => draft.value,
        useBundledLines: () => bundled.value,
        openConnection: ( link, trigger ) => emit( 'open-connection', link, trigger ),
        showPaperLinks( visible ) {
            drawEdges.value = visible;
        },
        showCards( nextLevel, fitted ) {
            if ( nextLevel !== 'dots' ) dismissPreview();
            level.value = nextLevel;
            overview.value = fitted;
        },
        showRoads( next, active ) {
            highlighted.value = null;
            roads.value = next.map( ( road ) => ( {
                ...road,
                faded:
                    active &&
                    !road.links.some( ( link ) => link.from === active || link.to === active ),
            } ) );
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
}

function setDimension( show3D ) {
    if ( !show3D ) locateRequest.value = null;
    in3D.value = show3D;
}

function leaveGalaxy( show3D, context ) {
    locateRequest.value = null;
    setDimension( show3D );
    emit( 'visit-galaxy', '', context );
}

// A visit from a surface must never change the original paper selection.
const returnTrip = computed( () =>
    byId.value.has( props.planetVisit?.id ) ? props.planetVisit : null,
);
function locateFromGalaxy( { id, space } ) {
    if ( draft.value || !byId.value.has( id ) ) return;
    if ( space ) showPaperIn3D( id );
    else showPaperIn2D( id );
}

function showPaperIn3D( id ) {
    if ( !subgraphIds.value?.has( id ) ) subgraphIds.value = null;
    locateRequest.value = { id, inspect: true };
    setDimension( true );
}

async function showPaperIn2D( id ) {
    setDimension( false );
    await nextTick();
    canvas?.locatePaper( id );
}

function toggleType( type ) {
    const types = enabled.value;
    if ( types.has( type ) ) types.delete( type );
    else types.add( type );
    props.memory.enabled = [ ...types ];
    canvas?.refreshFilters();
}

async function locatePaper( id ) {
    if ( inSubgraph.value && !subgraphIds.value.has( id ) ) {
        showFullMap();
        await nextTick();
    }
    if ( !in3D.value ) return canvas?.locatePaper( id );
    locateRequest.value = { id };
}

function locate( id, control ) {
    if ( !id ) return;
    control.closest( 'dialog' )?.close();
    locatePaper( id );
}
defineExpose( { locatePaper, locateFromGalaxy } );

function clearBrowse() {
    browseQuery.value = '';
    checkedOnly.value = false;
    browseInput.value.focus();
}

function selectMatch( event ) {
    if ( !browsePapers.value.length ) return;
    if ( browseResults.value ) {
        if ( !browseResults.value.length ) return;
        if ( browseResults.value.length === 1 )
            return emit( 'show-result', browseResults.value[ 0 ].href );
    } else if ( browsePapers.value.length === 1 ) {
        const id = browsePapers.value[ 0 ].id;
        return draft.value ? togglePaper( id ) : locate( id, event.currentTarget );
    }
    const firstGroup = event.currentTarget.closest( '.paper-results' ).querySelector( 'details' );
    firstGroup.open = true;
    firstGroup.querySelector( browseResults.value ? '.browse-result' : '.paper-result' ).focus();
}

function openPaper( paper, event ) {
    emit( 'open-paper', paper.id, undefined, event.currentTarget );
}

onMounted( mountCanvas );
watch( lineStyle, ( style ) => {
    props.memory.lineStyle = style;
    highlighted.value = null;
    roads.value = [];
    canvas?.refreshFilters();
} );
// The original renderer measures and binds the individual paths after Vue inserts them.
watch(
    drawEdges,
    ( visible ) => {
        if ( visible ) canvas?.refreshEdges();
    },
    { flush: 'post' },
);
const canvasInputs = [ papers, in3D, () => !!props.galaxyHash ];
watch( canvasInputs, clearOverlays );
watch( canvasInputs, mountCanvas, { flush: 'post' } );
watch( selectionLinks, ( links ) => canvas?.setSelectionLinks( links ), { flush: 'post' } );
watch(
    [ inSubgraph, () => !!draft.value ],
    () => {
        const target = in3D.value ? '.space-scene' : '.network-viewport';
        root.value?.querySelector( target )?.focus( { preventScroll: true } );
    },
    { flush: 'post' },
);
onBeforeUnmount( () => canvas?.dispose() );
</script>

<template>
    <section
        ref="root"
        class="network-shell"
        :class="{ selecting: draft }"
        aria-labelledby="network-heading"
        @pointerdown.capture="pressMap"
        @keydown.esc="
            !galaxyHash && ( draft ? cancelSelection() : touchPreview && dismissPreview( true ) )
        "
    >
        <h1 id="network-heading" class="sr-only">{{ data.title }}</h1>
        <Teleport v-if="!galaxyHash" to="#network-guide">
            <div v-if="browsing" class="paper-results">
                <div v-if="draft" class="selection-summary">
                    <strong role="status">{{ draft.size }} selected</strong>
                    <button type="button" :disabled="!draft.size" @click="draft.clear()">
                        Clear selection
                    </button>
                </div>
                <form role="search" aria-label="Mapped papers" @submit.prevent="selectMatch">
                    <input
                        ref="browseInput"
                        v-model="browseQuery"
                        id="map-paper-search"
                        type="search"
                        autocomplete="off"
                        aria-label="Search mapped papers"
                        placeholder="Title, author, ID, DOI or N3 T4"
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
                            <template v-if="browseResults">
                                · {{ browseResults.length }}
                                {{ browseResults.length === 1 ? 'result' : 'results' }}
                            </template>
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
                <p v-else-if="browseResults && !browseResults.length" class="browse-empty">
                    {{
                        browseAddress.code
                            ? 'No result with this code is on the current map.'
                            : 'No result with this number or ID matches the current filters.'
                    }}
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
                        <small>
                            <template v-if="draft">
                                {{ group.papers.filter( ( p ) => draft.has( p.id ) ).length }} /
                            </template>
                            {{ group.papers.length }}
                        </small>
                    </summary>
                    <button
                        v-if="draft && group.papers.length > 1"
                        type="button"
                        class="group-selection"
                        @click="toggleGroup( group.papers )"
                    >
                        {{ group.papers.every( ( p ) => draft.has( p.id ) ) ? 'Deselect' : 'Select' }}
                        all {{ group.papers.length }} in this group
                    </button>
                    <template v-for="paper in group.papers" :key="paper.id">
                        <a
                            v-for="{ result, href } in browseResults && resultHits.get( paper.id )"
                            :key="href"
                            class="browse-result"
                            :href="href"
                            @click.left.exact.prevent="emit( 'show-result', href )"
                        >
                            <strong>
                                {{ paper.id }} {{ result.code }}
                                <template v-if="result.numbering.caption">
                                    · {{ result.numbering.caption }}
                                </template>
                                · Open in matrix →
                            </strong>
                            <span v-html="rich( result.claim.title )"></span>
                        </a>
                        <button
                            class="paper-result"
                            type="button"
                            :title="paper.title"
                            :aria-pressed="draft ? draft.has( paper.id ) : undefined"
                            @click="
                                draft
                                    ? togglePaper( paper.id )
                                    : locate( paper.id, $event.currentTarget )
                            "
                        >
                            <span>
                                {{ paper.year }}
                                <br />
                                {{ paper.id }}
                            </span>
                            <span>
                                {{ browseTerm && !browseResults ? paper.title : paper.shortTitle }}
                                <small v-if="matchCounts">{{ matchLabel( paper.id ) }}</small>
                                <small v-if="browseTerm && !browseResults">
                                    {{ paper.authors.join( ' · ' ) }}
                                </small>
                            </span>
                            <span aria-hidden="true">
                                {{ draft ? ( draft.has( paper.id ) ? '✓' : '' ) : '↗' }}
                            </span>
                        </button>
                    </template>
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
                                {{ paper.id }} ·
                                {{ paper.tier === 'secondary' ? 'Related' : 'Core' }} ·
                                {{ paper.year }} · {{ paper.shortTitle }}
                            </option>
                        </select>
                    </label>
                </div>
                <h3>Explore the map</h3>
                <p>
                    Press / to find a paper by ID. Enter N3 T4 or N3 Theorem 3.10 to open the same
                    result in the matrix. Enter #T4 to see that code across the papers on this map.
                </p>
                <p>
                    Select Galaxy for a 3D star map. Each star represents a research area. Select a
                    planet to inspect a paper and its results.
                </p>
                <p>
                    The atlas includes {{ data.papers.length }}
                    {{ data.papers.length === 1 ? 'paper' : 'papers' }} and {{ citationCount }}
                    {{ citationCount === 1 ? 'citation' : 'citations' }}. Each group contains papers
                    from one research area. Each area has its own color. Core papers have a thicker
                    border in the overview.
                </p>
                <p v-if="data.scope?.originalPaperIds">{{ data.scope.note }}</p>
                <SpaceGuide v-if="in3D" :years="years" />
                <ul v-else>
                    <li>
                        Choose Select papers, then select two or more cards or dots. Use List to
                        search for papers or select a whole group. Select View subgraph to see their
                        connections. You can switch between 2D and 3D, edit your selection, or
                        select Full map to return.
                    </li>
                    <li>
                        In Select papers, drag from empty space to draw a rectangle. Each card or
                        dot fully inside it switches between selected and unselected. Press Escape
                        before you release to undo the drag. To pan, hold Shift while dragging or
                        use two fingers.
                    </li>
                    <li>
                        The Atlas opens in 2D. Select 3D to use publication year as the third axis.
                        When you switch views, each map remembers its position. Select Show in 3D on
                        a full paper card or in a dot preview to inspect that paper.
                    </li>
                    <li>
                        Select Dots to see one dot per paper. A ring marks a core paper. Hover over
                        a dot or focus it to read the title. On a touchscreen, tap a dot to preview
                        the paper. Select Open paper to read it. Select Cards to return. The map
                        also shows dots at 18% zoom or less.
                    </li>
                    <li>
                        In the overview, each number counts all visible links between two groups.
                        Select the number to read about both groups and check the sources.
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
                    <li>
                        Use the line style menu next to Dots or Cards. Bundled lines combine links
                        of the same type and direction. Select a thick section to see its links.
                        Choose Original to see separate paper links and one line per group pair.
                    </li>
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
                <details v-if="!in3D" class="line-key">
                    <summary>Connection legend</summary>
                    <dl>
                        <template v-for="( relation, type ) in relationTypes" :key="type">
                            <dt>{{ relation.label }}</dt>
                            <dd>{{ relation.description }}</dd>
                        </template>
                    </dl>
                    <h3>Line width</h3>
                    <p v-if="bundled">
                        A thicker line carries more links. Colors separate the types. Arrows show
                        the direction of citations and framework links.
                    </p>
                    <p v-else>
                        Thicker group lines carry more links. For individual papers, thicker lines
                        indicate higher importance. Select a line to check its sources.
                    </p>
                    <p v-for="item in lineWidths" :key="item.label" class="line-key-row">
                        <svg viewBox="0 0 64 16" aria-hidden="true">
                            <path
                                d="M3 8H61"
                                fill="none"
                                stroke="currentColor"
                                :stroke-width="item.width"
                                vector-effect="non-scaling-stroke"
                            />
                        </svg>
                        <span>{{ item.label }}</span>
                    </p>
                </details>
            </div>
        </Teleport>
        <Teleport v-if="!galaxyHash" to=".masthead">
            <div class="map-dimensions" role="group" aria-label="Map view">
                <button
                    type="button"
                    aria-label="2D view"
                    :aria-pressed="!in3D"
                    @click="setDimension( false )"
                >
                    2D
                </button>
                <button
                    type="button"
                    aria-label="3D view"
                    :aria-pressed="in3D"
                    @click="setDimension( true )"
                >
                    3D
                </button>
                <button
                    v-if="!draft"
                    type="button"
                    class="galaxy-button"
                    :data-return-planet="returnTrip?.id"
                    :aria-label="
                        returnTrip ? 'Return to ' + returnTrip.id + ' in Galaxy' : 'Galaxy view'
                    "
                    :title="
                        returnTrip
                            ? 'Return to ' + returnTrip.id + ' in Galaxy'
                            : 'Explore papers as planets in 3D'
                    "
                    @click="emit( 'visit-galaxy', returnTrip?.href || galaxyHome )"
                >
                    <svg
                        viewBox="0 0 24 24"
                        width="20"
                        height="20"
                        fill="none"
                        stroke="currentColor"
                        stroke-width="1.6"
                        aria-hidden="true"
                    >
                        <ellipse cx="12" cy="12" rx="11.5" ry="4.5" transform="rotate(-36 12 12)" />
                        <path
                            v-if="returnTrip"
                            d="M2 4v6h6M2 10a10 10 0 0 1 18-2"
                            stroke-width="2"
                        />
                        <path
                            v-else
                            d="m12 5 1.6 5.3L19 12l-5.4 1.7L12 19l-1.6-5.3L5 12l5.4-1.7Z"
                            fill="currentColor"
                            stroke="none"
                        />
                        <circle cx="6" cy="5" r="1" fill="currentColor" />
                    </svg>
                    <span>Galaxy</span>
                </button>
            </div>
        </Teleport>
        <div v-if="!galaxyHash && !in3D" class="map-footer">
            <div class="network-controls paper-controls" role="group" aria-label="Paper controls">
                <button
                    data-net-action="dots"
                    :title="dots ? 'Show paper cards' : 'Show all papers as dots'"
                    @click="canvas.toggleDots()"
                >
                    {{ dots ? 'Cards' : 'Dots' }}
                </button>
                <label class="line-style" title="2D line style">
                    <svg
                        width="20"
                        height="20"
                        viewBox="0 0 20 20"
                        fill="none"
                        stroke="currentColor"
                        stroke-width="1.6"
                        stroke-linecap="round"
                        aria-hidden="true"
                    >
                        <template v-if="bundled">
                            <path
                                d="M2 4C6 4 5 10 8 10H12C15 10 14 4 18 4M2 16C6 16 5 10 8 10H12C15 10 14 16 18 16"
                            />
                            <path d="M7 10H13" stroke-width="3" />
                        </template>
                        <path v-else d="M2 4L18 16M2 16L18 4M2 10H18" />
                    </svg>
                    <select v-model="lineStyle" data-net-action="lines" aria-label="2D line style">
                        <option value="bundled">Bundled</option>
                        <option value="original">Original</option>
                    </select>
                </label>
                <button data-net-action="clear" hidden @click="canvas.clearFocus()">
                    Clear focus
                </button>
                <SelectPapersButton
                    v-if="!draft && !inSubgraph && papers.length > 1"
                    title="Select papers individually or drag a rectangle around them"
                    @click="startSelection( memory.focus ? [ memory.focus ] : [] )"
                />
            </div>
            <SpaceSelectionBar
                v-if="draft || inSubgraph"
                :choosing="!!draft"
                :count="draft?.size ?? papers.length"
                :links="selectionLinks.size"
                @browse="emit( 'browse-papers' )"
                @clear="draft.clear()"
                @cancel="cancelSelection"
                @apply="viewSubgraph()"
                @edit="startSelection()"
                @restore="showFullMap"
            />
            <span
                v-else-if="dots && papers.length"
                class="dot-key"
                :class="{ 'match-key': matchCounts }"
            >
                <span v-if="matchCounts">Match</span>
                <span v-else>
                    Core
                    <span>paper</span>
                </span>
            </span>
            <div class="network-controls view-controls" role="group" aria-label="Map controls">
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
                <button
                    data-net-action="fit"
                    :aria-label="fitLabel"
                    :title="fitLabel"
                    @click="canvas.toggleOverview()"
                >
                    <svg
                        width="18"
                        height="18"
                        viewBox="0 0 20 20"
                        stroke="currentColor"
                        stroke-width="1.6"
                        fill="none"
                        stroke-linecap="round"
                        stroke-linejoin="round"
                        aria-hidden="true"
                    >
                        <path v-if="overview" d="M7 3L2 8L7 13M2 8H12A5 5 0 0 1 12 18H9" />
                        <path v-else d="M7 3H3V7M13 3H17V7M17 13V17H13M7 17H3V13" />
                    </svg>
                    <span>{{ fitLabel }}</span>
                </button>
            </div>
        </div>
        <PaperGalaxy
            v-if="galaxyHash"
            :key="fullGalaxy ? 'all' : 'local'"
            :hash="galaxyHash"
            :data="data"
            :papers="fullGalaxy ? data.papers : papers"
            :map-papers="draft ? undefined : byId"
            :connections="fullGalaxy ? allConnections : connections"
            :enabled="enabled"
            :matches="galaxyMatches"
            :previous-3d="in3D"
            :subgraph="inSubgraph && !fullGalaxy"
            @toggle-type="toggleType"
            @visit="( href, context ) => emit( 'visit-galaxy', href, context )"
            @title="emit( 'galaxy-title', $event )"
            @open="( href, trigger, position ) => emit( 'open-page', href, trigger, position )"
            @exit="leaveGalaxy"
            @full-map="showFullMap"
        />
        <PaperSpace
            v-else-if="in3D"
            :key="inSubgraph ? 'subgraph' : 'all'"
            :saved-camera="inSubgraph ? subgraphCamera : spaceCamera"
            :subgraph="inSubgraph"
            :draft="draft"
            :locate-request="locateRequest"
            :years="years"
            :papers="papers"
            :connections="visibleLinks"
            :draft-links="draft ? selectionLinks : undefined"
            :tones="tones"
            :match-counts="matchCounts"
            @save-camera="saveCamera"
            @start-selection="startSelection"
            @toggle-paper="togglePaper"
            @clear-selection="draft.clear()"
            @cancel-selection="cancelSelection"
            @view-subgraph="viewSubgraph"
            @full-map="showFullMap"
            @browse-papers="emit( 'browse-papers' )"
            @open-paper="( id, layer, trigger ) => emit( 'open-paper', id, layer, trigger )"
            @open-connection="( link, trigger ) => emit( 'open-connection', link, trigger )"
            @show-in-2d="showPaperIn2D"
        />
        <div
            v-else
            :key="inSubgraph ? 'selected-papers' : 'all-papers'"
            class="network-viewport"
            :class="{ 'individual-links': draft || inSubgraph }"
            :data-query="query"
            tabindex="0"
            role="region"
            :aria-label="
                draft
                    ? 'Select papers. Toggle a paper with Space or drag a rectangle from empty space. Use the arrow keys to pan.'
                    : 'Paper canvas. Use the arrow keys to pan and plus or minus to zoom.'
            "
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
                        v-for="link in drawEdges ? connections : []"
                        :key="link.id"
                        class="network-edge"
                        :data-edge="link.id"
                        :data-type="link.type"
                        :data-from="link.from"
                        :data-to="link.to"
                        :style="{
                            '--relation-color': relationTypes[ link.type ].color,
                            '--weight': relationWidth( link ),
                        }"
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
                    <g
                        v-for="road in roads"
                        :key="road.key"
                        class="connection-road"
                        :class="{
                            inactive: draft,
                            faded: highlighted
                                ? !road.links.some( ( link ) => highlightedLinks.has( link ) )
                                : road.faded,
                            highlighted: highlighted === road,
                        }"
                        :data-type="road.type"
                        :data-count="road.links.length"
                        :data-group-road="road.pair"
                        :style="{ '--relation-color': relationTypes[ road.type ].color }"
                    >
                        <path class="network-wire" :stroke-width="road.width" :d="road.d" />
                        <path
                            v-if="road.arrowD && road.links.length > 1"
                            class="network-arrow arrow-gap"
                            :d="road.arrowD"
                            aria-hidden="true"
                        />
                        <path
                            v-if="road.arrowD"
                            class="network-arrow"
                            :d="road.arrowD"
                            aria-hidden="true"
                        />
                        <path
                            class="network-hit"
                            :d="road.d"
                            :stroke-width="road.hitWidth"
                            :tabindex="draft ? -1 : 0"
                            role="button"
                            :aria-disabled="!!draft"
                            :aria-label="describeBundle( road )"
                            :aria-description="
                                road.links.length > 1 ? previewLinks( road ) : undefined
                            "
                            :aria-haspopup="road.links.length > 1 ? 'dialog' : undefined"
                            @pointermove="previewBundle( road, $event )"
                            @pointerleave="highlighted = null"
                            @focus="previewBundle( road, $event )"
                            @blur="highlighted = null"
                            @keydown.esc="highlighted = null"
                            @click="inspectRoad( road, $event.currentTarget )"
                            @keydown.enter.prevent="inspectRoad( road, $event.currentTarget )"
                            @keydown.space.prevent="inspectRoad( road, $event.currentTarget )"
                        />
                    </g>
                    <g
                        v-for="bundle in bundles"
                        :key="'group-' + bundle.key"
                        class="group-link"
                        :class="{
                            muted:
                                highlighted &&
                                highlighted !== bundle &&
                                highlighted.pair !== bundle.key,
                        }"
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
                        <template v-if="!bundled">
                            <path class="group-wire" :d="bundle.d" :stroke-width="bundle.width" />
                            <path class="network-hit" :d="bundle.d" />
                        </template>
                        <g class="group-link-count" :transform="bundle.badge">
                            <path class="group-count-target" d="M-16 -16h32v32h-32z" />
                            <circle r="10" />
                            <text text-anchor="middle" dy=".35em">{{ bundle.links.length }}</text>
                        </g>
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
                            :data-linked="highlightedPapers?.has( paper.id )"
                            :data-picked="draft ? draft.has( paper.id ) : undefined"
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
                                    <b class="map-id">{{ paper.id }}</b>
                                    {{ paper.year }}
                                    <template v-if="detailed && matchCounts?.has( paper.id )">
                                        · {{ matchLabel( paper.id ) }}
                                    </template>
                                </span>
                                <button
                                    v-if="detailed && !draft"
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
                                    :aria-pressed="draft ? draft.has( paper.id ) : undefined"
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
                            <footer v-if="level === 'full' && !draft">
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
                                    :aria-pressed="mapMemory.focus === paper.id"
                                    @click="canvas.setFocus( paper.id )"
                                >
                                    Connections
                                </button>
                                <button
                                    type="button"
                                    :aria-label="'Show in 3D, ' + paper.shortTitle"
                                    @click="showPaperIn3D( paper.id )"
                                >
                                    Show in 3D
                                </button>
                            </footer>
                        </article>
                    </div>
                </section>
            </div>
            <div class="selection-rectangle" hidden aria-hidden="true"></div>
        </div>
        <p v-if="!galaxyHash && matchCounts?.size === 0" class="network-empty" role="status">
            No papers match. Select Results to change the filters.
        </p>
        <p v-else-if="!galaxyHash && !papers.length" class="network-empty">
            {{
                !data.papers.length
                    ? 'This atlas contains no public papers.'
                    : secondary
                      ? 'No papers match. Try another keyword.'
                      : 'No papers match. Try another keyword or include related papers.'
            }}
        </p>
        <div v-if="!galaxyHash && !in3D" class="network-tooltip" role="tooltip" hidden></div>
        <aside
            v-if="touchPreview"
            class="dot-preview"
            :class="{ 'at-bottom': previewAtBottom }"
            :data-tone="tones.get( paperGroupName( touchPreview.paper ) )"
            aria-labelledby="dot-preview-title"
        >
            <p>
                {{ touchPreview.paper.id }} · {{ touchPreview.paper.year }} ·
                {{ paperGroupName( touchPreview.paper ) }}
                <template v-if="matchCounts">· {{ matchLabel( touchPreview.paper.id ) }}</template>
            </p>
            <h2 id="dot-preview-title">{{ touchPreview.paper.title }}</h2>
            <div>
                <button ref="openPreviewButton" type="button" @click="openPreview">
                    Open paper
                </button>
                <button type="button" @click="showPaperIn3D( touchPreview.paper.id )">
                    Show in 3D
                </button>
                <button type="button" @click="dismissPreview( true )">Dismiss</button>
            </div>
        </aside>
        <ConnectionBundle
            v-if="inspected"
            :bundle="inspected"
            :papers="byId"
            @close="inspected = null"
            @open-connection="openConnection"
            @open-group="inspectBundle( inspected, roadTrigger )"
        />
        <aside v-if="highlighted" class="group-preview" :style="previewStyle" role="tooltip">
            <template v-if="highlighted.reading">
                <strong>{{ highlighted.reading.title }}</strong>
                <p>{{ highlighted.reading.summary }}</p>
            </template>
            <template v-else>
                <strong>{{ describeBundle( highlighted ) }}</strong>
                <p v-if="highlighted.links.length > 1" class="road-examples">
                    {{ previewLinks( highlighted ) }}
                </p>
            </template>
        </aside>
    </section>
</template>
