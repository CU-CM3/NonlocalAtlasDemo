<script setup>
import { nextTick, onBeforeUnmount, onMounted, ref, shallowRef } from 'vue';
import DiscoveryPanel from '@/views/DiscoveryPanel.vue';
import PaperNetwork from '@/components/PaperNetwork.vue';
import ResearchMap from '@/views/ResearchMap.vue';
import WorkflowPanel from '@/views/WorkflowPanel.vue';
import AtlasPage from '@/views/AtlasPage.vue';
import { createPageIndex, groupHref, linkHref, paperHref } from '@/router/index.js';

const { data } = defineProps( { data: { type: Object, required: true } } );
const index = createPageIndex( data );
const { items } = index;
const page = shallowRef( null );
const article = ref( null );
const atlasTitle = document.title;
const scrollRestoration = history.scrollRestoration;
let opener;
let originScroll = 0;
let entry = 0;
const mode = ref( 'reading' );
const visitedDiscovery = ref( false );
const secondary = ref( true );
const count = ref( data.papers.length );
const help = ref( null );
const browsing = ref( false );
const discovery = ref( null );
const main = ref( null );
const memory = {};

async function openHelp( showPapers = false ) {
    browsing.value = showPapers;
    await nextTick();
    help.value.showModal();
    help.value.querySelector( '.help-body' ).scrollTop = 0;
}

function helpShortcut( event ) {
    if ( page.value ) return;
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
    if ( destination === 'discovery' ) discovery.value.focusSearch();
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

function openRecord( id, _layer, trigger ) {
    const item = items.get( id );
    if ( !item ) return;
    const paperId = item.kind === 'paper' ? id : item.paperId;
    const claimId = item.kind === 'claim' ? id : undefined;
    openPage( paperHref( paperId, claimId ), trigger );
}

function openPage( href, trigger = document.activeElement ) {
    if ( href === location.hash && page.value ) return;
    if ( !page.value ) {
        opener = trigger;
        originScroll = window.scrollY;
        // The research map also uses legacy record hashes for its inspector.
        history.replaceState( null, '', location.pathname + location.search );
    }
    const depth = page.value ? history.state?.depth : 0;
    history.pushState(
        { depth: depth == null ? null : depth + 1, previous: page.value?.title, entry: ++entry },
        '',
        href,
    );
    followLocation();
}

async function followLocation() {
    const record = index.resolve( location.hash );
    if ( !record && !page.value ) return;
    if ( help.value.open ) help.value.close();
    article.value?.remember();
    page.value = record && {
        ...record,
        key: location.hash + ':' + ( history.state?.entry ?? 0 ),
        previous: history.state?.previous,
    };
    document.title = record ? record.title + ' · ' + atlasTitle : atlasTitle;
    await nextTick();
    if ( record ) return;
    window.scrollTo( 0, originScroll );
    const target = opener?.isConnected ? opener : main.value;
    target.focus( { preventScroll: true } );
}

function returnToMap() {
    if ( history.state?.depth ) return history.go( -history.state.depth );
    history.replaceState( null, '', location.pathname + location.search );
    followLocation();
}

onMounted( () => {
    history.scrollRestoration = 'manual';
    window.addEventListener( 'hashchange', followLocation );
    document.addEventListener( 'keydown', helpShortcut );
    followLocation();
} );
onBeforeUnmount( () => {
    history.scrollRestoration = scrollRestoration;
    window.removeEventListener( 'hashchange', followLocation );
    document.removeEventListener( 'keydown', helpShortcut );
} );
</script>

<template>
    <KeepAlive :max="12">
        <AtlasPage
            v-if="page"
            ref="article"
            :origin="mode"
            :key="page.key"
            :page="page"
            :data="data"
            :index="index"
            @open="openPage"
            @return="returnToMap"
        />
    </KeepAlive>
    <a v-if="!page" class="skip-link" href="#main-content">Skip to workspace</a>

    <header :hidden="!!page" class="masthead" :class="{ 'on-canvas': mode === 'reading' }">
        <button
            v-if="mode === 'reading' && data.papers.length"
            class="find-paper"
            aria-controls="discovery-panel"
            @click="navigate( 'discovery' )"
        >
            <svg viewBox="0 0 24 24" width="18" height="18" aria-hidden="true">
                <circle cx="10" cy="10" r="7" />
                <path d="m15 15 6 6" />
            </svg>
            Find papers
        </button>
        <button
            v-if="mode === 'reading' && data.papers.length"
            class="browse-groups"
            aria-haspopup="dialog"
            aria-controls="atlas-help"
            title="Browse map papers by group"
            @click="openHelp( true )"
        >
            <svg viewBox="0 0 24 24" width="18" height="18" aria-hidden="true">
                <path d="M4 4h6v6H4zM14 4h6v6h-6zM4 14h6v6H4zM14 14h6v6h-6z" />
            </svg>
            <span>
                {{ count }}
                <template v-if="!secondary">of {{ data.papers.length }}</template>
                {{ count === 1 ? 'paper' : 'papers' }}
            </span>
        </button>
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
            @click="openHelp()"
            aria-label="Help"
            aria-haspopup="dialog"
            aria-controls="atlas-help"
            title="Help (?)"
        >
            ?
        </button>
    </header>

    <dialog id="atlas-help" ref="help" aria-labelledby="atlas-help-title" :class="{ browsing }">
        <header class="help-heading">
            <h2 id="atlas-help-title">{{ browsing ? 'Papers on the map' : 'Atlas guide' }}</h2>
            <form method="dialog">
                <button
                    type="submit"
                    :aria-label="browsing ? 'Close groups' : 'Close help'"
                    autofocus
                >
                    Close
                </button>
            </form>
        </header>
        <div class="help-body">
            <p v-if="browsing" class="browse-intro">
                Select a group, then choose a paper to center it on the map.
            </p>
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
                    Search covers the papers in NonlocalAtlas that are outside the map. Your search
                    terms stay in this browser.
                </p>
                <p>
                    Check citations compares atlas DOIs with reference lists in Crossref. The paper
                    can contain citations that Crossref omits.
                </p>
                <p>Export search results saves the matching records as a JSON file.</p>
            </section>
        </div>
        <div v-if="browsing && !secondary" class="help-links">
            <button type="button" @click="setScope( true )">Include related papers</button>
        </div>
        <nav v-else-if="!browsing" class="help-links" aria-label="Explore the atlas">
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
        :hidden="!!page"
        tabindex="-1"
        ref="main"
        class="workspace"
        :class="{ 'simple-mode': mode !== 'map', 'reading-mode': mode === 'reading' }"
    >
        <ResearchMap
            v-if="mode === 'map'"
            :data="data"
            :items="items"
            @open-paper="openRecord"
            @open-connection="( id ) => openPage( linkHref( id ) )"
        />
        <div class="center" :hidden="mode === 'map'">
            <section
                v-if="mode === 'reading'"
                aria-label="Paper map"
                id="reading-panel"
                class="reading-panel"
            >
                <PaperNetwork
                    v-if="data.papers.length"
                    :data="data"
                    :browsing="browsing"
                    :secondary="secondary"
                    :memory="memory"
                    @open-paper="openRecord"
                    @open-connection="( link, trigger ) => openPage( linkHref( link.id ), trigger )"
                    @open-group="
                        ( bundle, enabled, trigger ) =>
                            openPage( groupHref( bundle, secondary, enabled ), trigger )
                    "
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
                ref="discovery"
                v-if="visitedDiscovery"
                v-show="mode === 'discovery'"
                :data="data"
                @open-paper="openRecord"
            />
        </div>
    </main>
</template>
