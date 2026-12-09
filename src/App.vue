<script setup>
import { nextTick, onBeforeUnmount, onMounted, ref } from 'vue';
import DiscoveryPanel from '@/views/DiscoveryPanel.vue';
import PaperNetwork from '@/components/PaperNetwork.vue';
import ResearchMap from '@/views/ResearchMap.vue';
import WorkflowPanel from '@/views/WorkflowPanel.vue';
import { restoreLocation } from '@/router/index.js';
import { paperGroupName } from './paper-groups.js';
import { createReadingWindow, createConnectionWindow } from './reading-window.js';

const { data } = defineProps( { data: { type: Object, required: true } } );
const items = new Map();
for ( const [ rows, kind ] of [
    [ data.papers, 'paper' ],
    [ data.tasks, 'task' ],
    [ data.claims, 'claim' ],
] ) {
    for ( const item of rows ) items.set( item.id, { ...item, kind } );
}
const mode = ref( 'reading' );
const visitedDiscovery = ref( false );
const query = ref( '' );
const secondary = ref( true );
const count = ref( data.papers.length );
const help = ref( null );
const trigger = ref( null );
const main = ref( null );
const networkKey = ref( 0 );
const memory = {};
let reader;
let connections;

function openHelp() {
    trigger.value.focus( { preventScroll: true } );
    help.value.showModal();
}

function helpShortcut( event ) {
    if ( event.key !== '?' || event.ctrlKey || event.metaKey || event.altKey ) return;
    if (
        event.target.closest( 'input, textarea, select, [contenteditable="true"]' ) ||
        document.querySelector( 'dialog[open]' )
    )
        return;
    event.preventDefault();
    openHelp();
}

async function navigate( destination ) {
    if ( help.value.open ) help.value.close();
    if ( destination === 'discovery' ) visitedDiscovery.value = true;
    mode.value = destination;
    await nextTick();
    main.value.focus( { preventScroll: true } );
    window.scrollTo( 0, 0 );
}

async function setScope( includeRelated ) {
    if ( includeRelated && !secondary.value ) memory.revealScope = true;
    if ( !includeRelated && secondary.value ) {
        memory.pose = null;
        memory.overview = false;
    }
    secondary.value = includeRelated;
    history.replaceState( null, '', location.pathname + location.search );
    await nextTick();
    document.querySelector( '.paper-scope' )?.focus( { preventScroll: true } );
}

async function openRecord( id, layer = 1, options = {} ) {
    const item = items.get( id );
    if ( !item ) return;
    const paper = item.kind === 'paper' ? item : items.get( item.paperId );
    if ( paper.tier === 'secondary' ) secondary.value = true;
    if ( memory.foldedGroups?.delete( paperGroupName( paper ) ) ) networkKey.value++;
    query.value = '';
    mode.value = 'reading';
    await nextTick();
    if ( item.kind === 'claim' ) options = { ...options, claimId: item.id };
    reader.open( paper.id, layer, document.getElementById( 'map-paper-' + paper.id ), options );
}

const followLocation = () => restoreLocation( openRecord );

onMounted( () => {
    reader = createReadingWindow( data );
    connections = createConnectionWindow( data, ( ...args ) => reader.open( ...args ) );
    window.addEventListener( 'hashchange', followLocation );
    document.addEventListener( 'keydown', helpShortcut );
    followLocation();
} );
onBeforeUnmount( () => {
    window.removeEventListener( 'hashchange', followLocation );
    document.removeEventListener( 'keydown', helpShortcut );
    reader.close();
    reader.dialog.remove();
    connections.dialog.remove();
} );
</script>

<template>
    <a class="skip-link" href="#main-content">Skip to workspace</a>

    <header class="masthead" :class="{ 'on-canvas': mode === 'reading' }">
        <button
            type="button"
            id="back-to-map"
            data-mode="reading"
            :hidden="mode === 'reading'"
            @click="navigate( 'reading' )"
        >
            ← Paper map
        </button>
        <button
            type="button"
            id="help-trigger"
            @click="openHelp"
            ref="trigger"
            aria-label="Help"
            aria-haspopup="dialog"
            aria-controls="atlas-help"
            title="Help (?)"
        >
            ?
        </button>
    </header>

    <dialog id="atlas-help" ref="help" aria-labelledby="atlas-help-title">
        <header class="help-heading">
            <h2 id="atlas-help-title">Atlas guide</h2>
            <form method="dialog">
                <button type="submit" aria-label="Close help" autofocus>Close</button>
            </form>
        </header>
        <div class="help-body">
            <div id="map-search-tools" :hidden="mode !== 'reading'">
                <label for="deck-search">Find papers on the map</label>
                <input
                    id="deck-search"
                    v-model="query"
                    @keydown.esc.prevent="help.close()"
                    type="search"
                    placeholder="Title, author, DOI, or keyword"
                    autocomplete="off"
                />
                <small id="map-search-status" role="status">
                    {{ count }} {{ count === 1 ? 'paper' : 'papers' }} in this view.
                </small>
            </div>
            <div id="network-guide" :hidden="mode !== 'reading'"></div>
            <section id="workflow-guide" :hidden="mode !== 'workflow'">
                <h3>Research workflow</h3>
                <p>
                    Select a step to inspect the paper selection, citation records, or review
                    evidence.
                </p>
            </section>
            <section id="discovery-guide" :hidden="mode !== 'discovery'">
                <h3>Paper search</h3>
                <p>
                    Search sends your keywords and publication cutoff to Crossref. Duplicate records
                    appear only once.
                </p>
                <p>
                    Check citations compares atlas DOIs with reference lists in Crossref. The paper
                    can contain citations that Crossref omits.
                </p>
                <p>
                    Export search results saves the bibliographic records and their sources as a
                    JSON file.
                </p>
            </section>
        </div>
        <nav class="help-links" aria-label="Explore the atlas">
            <button
                v-if="data.papers.length"
                type="button"
                data-mode="map"
                @click="navigate( 'map' )"
                :aria-pressed="mode === 'map'"
                aria-controls="map-panel"
            >
                Research map
            </button>
            <button
                type="button"
                data-mode="workflow"
                @click="navigate( 'workflow' )"
                :aria-pressed="mode === 'workflow'"
                aria-controls="workflow-panel"
            >
                Workflow
            </button>
            <button
                type="button"
                data-mode="discovery"
                @click="navigate( 'discovery' )"
                :aria-pressed="mode === 'discovery'"
                aria-controls="discovery-panel"
            >
                Paper search
            </button>
            <a href="./THIRD_PARTY_NOTICES.txt" target="_blank" rel="noopener">Credits ↗</a>
        </nav>
    </dialog>

    <main
        id="main-content"
        tabindex="-1"
        ref="main"
        class="workspace"
        :class="{ 'simple-mode': mode !== 'map', 'reading-mode': mode === 'reading' }"
    >
        <ResearchMap v-if="mode === 'map'" :data="data" :items="items" @open-paper="openRecord" />
        <div class="center" :hidden="mode === 'map'">
            <section
                v-if="mode === 'reading'"
                aria-label="Paper map"
                id="reading-panel"
                class="reading-panel"
            >
                <PaperNetwork
                    v-if="data.papers.length"
                    :key="networkKey"
                    :data="data"
                    :query="query"
                    :secondary="secondary"
                    :memory="memory"
                    @open-paper="( ...args ) => reader.open( ...args )"
                    @open-connection="( ...args ) => connections.open( ...args )"
                    @set-scope="setScope"
                    @count="count = $event"
                />
                <p v-else class="atlas-loading" role="status">This atlas has no public papers.</p>
            </section>
            <WorkflowPanel
                v-show="mode === 'workflow'"
                :data="data"
                @open-paper="openRecord"
                @search="navigate( 'discovery' )"
            />
            <DiscoveryPanel
                v-if="visitedDiscovery"
                v-show="mode === 'discovery'"
                :data="data"
                @open-paper="openRecord"
            />
        </div>
    </main>
</template>
