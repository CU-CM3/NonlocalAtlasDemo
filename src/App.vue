<script setup>
import {
    computed,
    defineAsyncComponent,
    h,
    nextTick,
    onBeforeUnmount,
    onMounted,
    provide,
    reactive,
    ref,
    shallowRef,
    watch,
} from 'vue';
import {
    describeResultFilters,
    emptyFilters,
    readSearchLocation,
    searchHref,
} from './search-location.js';
import { countResultsByPaper, findResults, indexResults } from './result-search.js';
import { createPacketSelection, packetKey } from './packet-selection.js';
import { galaxyTravel, historyWriter, requestedAddress } from './galaxy/travel.js';
import ResultFinder from '@/views/ResultFinder.vue';
import DiscoveryPanel from '@/views/DiscoveryPanel.vue';
import PaperNetwork from '@/components/PaperNetwork.vue';
import WorkflowPanel from '@/views/WorkflowPanel.vue';
import {
    createPageIndex,
    groupHref,
    isGalaxy,
    linkHref,
    paperHref,
    readerHref,
    readLocatedPaper,
} from '@/router/index.js';

const AtlasPage = defineAsyncComponent( {
    loader: () => import( '@/views/AtlasPage.vue' ),
    loadingComponent: () => h( 'p', { class: 'atlas-loading', role: 'status' }, 'Loading page…' ),
    errorComponent: () =>
        h( 'p', { class: 'atlas-loading', role: 'alert' }, [
            'The page could not load. ',
            h( 'a', { href: './' }, 'Return to the paper map' ),
        ] ),
} );
const ResearchMap = defineAsyncComponent( () => import( '@/views/ResearchMap.vue' ) );
const ResearchPacket = defineAsyncComponent( () => import( '@/components/ResearchPacket.vue' ) );
const { data } = defineProps( { data: { type: Object, required: true } } );
const index = createPageIndex( data );
const { items } = index;
const page = shallowRef( null );
const article = ref( null );
const atlasTitle = document.title;
const scrollRestoration = history.scrollRestoration;
const returnPoints = {};
let entry = 0;
const mode = ref( 'reading' );
const searches = reactive( { results: { ...emptyFilters }, discovery: { ...emptyFilters } } );
const rows = computed( () => indexResults( data, index ) );
const matches = computed( () => findResults( rows.value, searches.results ) );
const matchCounts = computed( () => countResultsByPaper( matches.value ) );
const network = ref( null );
const mapHash = ref( '' );
const galaxyHash = ref( '' );
const visits = historyWriter();
provide( requestedAddress, () => visits.pending() ?? galaxyHash.value );
const planetVisit = shallowRef( null );
let galaxyTitle = 'Galaxy';
function setGalaxyTitle( title ) {
    galaxyTitle = title;
    if ( !page.value && galaxyHash.value ) document.title = title + ' · ' + atlasTitle;
}
const mappedResults = computed( () => readSearchLocation( mapHash.value )?.mode === 'resultMap' );
const resultMemory = shallowRef( {} );
watch(
    () => searchHref( mode.value, searches[ mode.value ] ),
    ( href ) => {
        if (
            href &&
            !page.value &&
            readSearchLocation( location.hash )?.mode === mode.value &&
            href !== location.hash
        )
            history.replaceState( history.state, '', href );
    },
);
const visited = reactive( new Set() );
const finder = ref( null );
const secondary = ref( true );
const visiblePapers = shallowRef( data.papers );
const visibleMatches = computed( () =>
    visiblePapers.value.map( ( paper ) => matchCounts.value.get( paper.id ) ).filter( Boolean ),
);
const resultCount = computed( () => visibleMatches.value.reduce( ( sum, n ) => sum + n, 0 ) );
const count = computed( () =>
    mappedResults.value ? visibleMatches.value.length : visiblePapers.value.length,
);
const help = ref( null );
const browseButton = ref( null );
const browsing = ref( false );
const discovery = ref( null );
const main = ref( null );
const memory = {};
const packet = createPacketSelection( rows, 'nonlocal-atlas:packet:' + location.pathname );
const packetDialog = ref( null );
const packetView = shallowRef( null );
let packetTrigger;
provide( packetKey, { ...packet, show: showPacket } );

async function showPacket( trigger, preview = null ) {
    packetTrigger = trigger;
    packetView.value = { preview };
    await nextTick();
    packetDialog.value.showModal();
}

function openPacketResult( href ) {
    packetDialog.value.close();
    openPage( href, packetTrigger );
}

async function removeFromPacket( row ) {
    const save = packetTrigger.closest( '.save-result' )?.querySelector( '.save-to-packet' );
    if ( row ) packet.toggle( row );
    else packet.clear();
    if ( packet.saved.value.length ) return;
    packetDialog.value.close();
    await nextTick();
    if ( save ) save.focus();
    else if ( packetTrigger?.isConnected && packetTrigger.closest( '.paper-galaxy' ) )
        packetTrigger.focus();
    else finder.value?.focusSearch();
}

function packetClosed() {
    if ( !packetDialog.value?.open ) packetView.value = null;
}

async function openHelp( showPapers = false ) {
    browsing.value = showPapers;
    await nextTick();
    help.value.showModal();
    help.value.querySelector( '.help-body' ).scrollTop = 0;
    if ( showPapers && matchMedia( '(pointer: fine)' ).matches )
        help.value.querySelector( '#map-paper-search' )?.focus();
}

function helpShortcut( event ) {
    if ( page.value || galaxyHash.value ) return;
    if ( event.key !== '?' || event.ctrlKey || event.metaKey || event.altKey ) return;
    if (
        event.target.closest( 'input, textarea, select, [contenteditable="true"]' ) ||
        document.querySelector( 'dialog[open]' )
    )
        return;
    event.preventDefault();
    openHelp();
}

// During a rapid sequence, Escape cancels the last uncommitted visit
// before the map can also move up a level. Leave editor keys to the control.
function cancelVisit( event ) {
    if (
        event.key === 'Escape' &&
        !event.repeat &&
        !event.isComposing &&
        !event.target.closest?.( 'input, select, dialog' ) &&
        !galaxyHash.value.startsWith( '#galaxy/year/' ) &&
        visits.cancel()
    )
        event.preventDefault();
}

async function showMode( destination, restoreOpener = false ) {
    if ( help.value.open ) help.value.close();
    visited.add( destination );
    mode.value = destination;
    await nextTick();
    if ( page.value || mode.value !== destination ) return;
    document.title = galaxyHash.value
        ? galaxyTitle + ' · ' + atlasTitle
        : mappedResults.value
          ? 'Results on the map · ' + atlasTitle
          : searches[ destination ]
            ? ( destination === 'results' ? 'Find results' : 'Paper search' ) + ' · ' + atlasTitle
            : atlasTitle;
    const point = returnPoints[ destination ];
    if ( restoreOpener && point?.trigger?.isConnected && point.hash === location.hash ) {
        window.scrollTo( 0, point.y );
        point.trigger.focus( { preventScroll: true } );
        return;
    }
    main.value.focus( { preventScroll: true } );
    window.scrollTo( 0, 0 );
    if ( destination === 'discovery' ) discovery.value.focusSearch();
    if ( destination === 'results' ) finder.value.focusSearch();
}

function navigate( destination ) {
    if ( destination === 'results' && mappedResults.value && history.state?.fromResults )
        return history.back();
    if ( planetVisit.value && destination !== mode.value ) {
        planetVisit.value = null;
        history.replaceState( { mode: mode.value }, '' );
    }
    if (
        mapHash.value ||
        ( destination !== mode.value && ( searches[ destination ] || searches[ mode.value ] ) )
    ) {
        if ( !mapHash.value && !searches[ mode.value ] )
            history.replaceState( { mode: mode.value }, '', location.pathname + location.search );
        const href =
            searchHref( destination, searches[ destination ] ) || location.pathname + location.search;
        history.pushState( { mode: destination }, '', href );
        mapHash.value = '';
    }
    showMode( destination );
}

async function setScope( includeRelated ) {
    if ( includeRelated && !secondary.value ) memory.revealScope = true;
    if ( !includeRelated && secondary.value ) {
        memory.pose = null;
        memory.overview = false;
    }
    secondary.value = includeRelated;
    planetVisit.value = null;
    mapHash.value = '';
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

function rememberGalaxy( { links, panel } ) {
    history.replaceState( { ...history.state, galaxyLinks: links, galaxyPanel: panel }, '' );
}

function openFromGalaxy( href, trigger, position ) {
    visits.write( 2, () => {
        rememberGalaxy( position );
        openPage( href, trigger );
    } );
}

function visitGalaxy(
    href,
    { links, panel, recover, fromScene, locate, flight, initialHighlight } = {},
) {
    visits.cancel();
    if ( href === galaxyHash.value ) return;
    if ( href && !galaxyHash.value && history.state?.planetOrigin?.href === href ) {
        const index = window.navigation?.currentEntry?.index ?? history.length - 1;
        if ( index > 0 ) return history.back();
    }
    const { back, replace } = galaxyTravel(
        galaxyHash.value,
        href,
        history.state?.galaxyReturn,
        fromScene,
        flight,
    );
    const target = href || mapHash.value || location.pathname + location.search;
    // Keep the original map scope when the reader uses the galaxy or a shared result link.
    const state = href
        ? { mode: 'reading', baseMap: mapHash.value, fullGalaxy: history.state?.fullGalaxy }
        : { mode: 'reading' };
    if ( !href && locate ) state.planetOrigin = { ...locate, href: galaxyHash.value };
    if ( initialHighlight ) state.galaxyPanel = { highlight: initialHighlight };
    const save =
        galaxyHash.value &&
        !recover &&
        !replace &&
        ( links || panel || history.state?.galaxyPanel || history.state?.galaxyLinks );
    visits.write(
        save ? 2 : 1,
        () => {
            if ( recover ) {
                // The browser can discard old history entries during a long reading session.
                history.replaceState( state, '', target );
            } else if ( replace ) {
                // Keep one entry while the reader changes the year or a source selection.
                history.replaceState(
                    { ...history.state, galaxyLinks: links, galaxyPanel: null },
                    '',
                    target,
                );
            } else {
                if ( back ) state.galaxyReturn = back;
                if ( save ) rememberGalaxy( { links, panel } );
                history.pushState( state, '', target );
            }
            followLocation();
        },
        href,
    );
}

function openPage( href, trigger = document.activeElement ) {
    if ( href === location.hash && page.value ) return;
    if ( isGalaxy( href ) ) {
        if ( href === page.value?.galaxyOrigin && history.state?.depth ) return returnToMap();
        // A reader can follow references beyond their selected subgraph. Expand only the
        // galaxy for that trip, so both original maps retain the user's selection.
        const members = page.value?.paper
            ? [ page.value.paper ]
            : page.value?.kind === 'comparison' && page.value.results
              ? page.value.results.map( ( row ) => row.paper )
              : page.value?.endpoints || data.papers;
        const visible = new Set( visiblePapers.value.map( ( paper ) => paper.id ) );
        const fullGalaxy = members.some( ( paper ) => !visible.has( paper.id ) );
        history.pushState( { mode: 'reading', baseMap: mapHash.value, fullGalaxy }, '', href );
        followLocation();
        return;
    }
    if ( !page.value ) {
        // The research map also uses legacy record hashes for its inspector.
        if ( !galaxyHash.value && !mapHash.value && !searches[ mode.value ] && !planetVisit.value )
            history.replaceState( { mode: mode.value }, '', location.pathname + location.search );
        returnPoints[ mode.value ] = { trigger, y: window.scrollY, hash: location.hash };
    }
    if ( href.startsWith( '#map/' ) ) {
        const fromResults = !page.value && mode.value === 'results';
        history.pushState( { mode: 'reading', fromResults }, '', href );
        followLocation();
        return;
    }
    const depth = page.value ? history.state?.depth : 0;
    history.pushState(
        {
            depth: depth == null ? null : depth + 1,
            origin: mode.value,
            galaxyOrigin: page.value ? page.value.galaxyOrigin : galaxyHash.value,
            sourceMap: page.value
                ? page.value.sourceMap
                : mappedResults.value
                  ? mapHash.value
                  : undefined,
            previous: page.value?.title,
            entry: ++entry,
        },
        '',
        href,
    );
    followLocation();
}

async function followLocation() {
    visits.cancel();
    if ( packetDialog.value?.open ) packetDialog.value.close();
    const galaxy = isGalaxy( location.hash );
    const base = galaxy ? history.state?.baseMap || '' : location.hash;
    const search = readSearchLocation( base );
    const resultMap = search?.mode === 'resultMap';
    const located = readLocatedPaper( base, items );
    const origin = !galaxy && history.state?.planetOrigin;
    const record = galaxy || search || located ? null : index.resolve( location.hash );
    const returning = !!page.value;
    if (
        !galaxy &&
        !galaxyHash.value &&
        !search &&
        !located &&
        !origin &&
        !record &&
        !returning &&
        ( location.hash || ( !mapHash.value && !searches[ mode.value ] ) )
    )
        return;
    if ( help.value.open ) help.value.close();
    article.value?.remember?.();
    if ( record ) {
        if ( history.state?.origin ) mode.value = history.state.origin;
        else if ( record.kind === 'comparison' ) mode.value = 'results';
        // Keep the search in browser history. A copied paper link stays independent of the search.
        const sourceMap = history.state?.sourceMap;
        const source = sourceMap && readSearchLocation( sourceMap );
        if ( record.paper && !record.claimId && source?.mode === 'resultMap' ) {
            const paperRows = rows.value.filter( ( row ) => row.paper.id === record.paper.id );
            record.mapMatches = findResults( paperRows, source.filters );
            record.mapFilters = describeResultFilters( source.filters );
        }
        page.value = {
            ...record,
            sourceMap,
            galaxyOrigin: history.state?.galaxyOrigin,
            // A scroll changes the reader bookmark, but it is still the same history entry.
            key:
                ( record.kind === 'reader' ? '#reader' : location.hash ) +
                ':' +
                ( history.state?.entry ?? 0 ),
            previous: history.state?.previous,
        };
        document.title = record.title + ' · ' + atlasTitle;
        return;
    }
    page.value = null;
    planetVisit.value = typeof origin?.href === 'string' && isGalaxy( origin.href ) ? origin : null;
    const withinGalaxy = galaxy && galaxyHash.value && !returning;
    galaxyHash.value = galaxy ? location.hash : '';
    if ( withinGalaxy && base === mapHash.value ) return;
    const previousMap = mapHash.value;
    mapHash.value = resultMap || located ? base : '';
    if ( resultMap && previousMap !== base ) resultMemory.value = {};
    if ( located && items.get( located ).tier !== 'core' ) secondary.value = true;
    if ( search ) Object.assign( searches[ resultMap ? 'results' : search.mode ], search.filters );
    const destination =
        galaxy || mapHash.value
            ? 'reading'
            : search?.mode || history.state?.mode || ( returning ? mode.value : 'reading' );
    const resume = returning && destination === mode.value && previousMap === mapHash.value;
    await showMode( destination, resume || ( !!previousMap && destination === 'results' ) );
    if ( planetVisit.value && !returning && !page.value && !galaxyHash.value )
        return network.value?.locateFromGalaxy( planetVisit.value );
    if ( located && !galaxy && !resume && !page.value && mapHash.value === location.hash )
        network.value?.locatePaper( located );
}

function returnToMap() {
    if ( history.state?.depth ) return history.go( -history.state.depth );
    const href =
        searchHref( mode.value, searches[ mode.value ] ) || location.pathname + location.search;
    history.replaceState( { mode: mode.value }, '', href );
    followLocation();
}

onMounted( () => {
    history.scrollRestoration = 'manual';
    window.addEventListener( 'hashchange', followLocation );
    window.addEventListener( 'pagehide', visits.cancel );
    window.addEventListener( 'popstate', visits.cancel );
    window.addEventListener( 'keydown', cancelVisit, true );
    document.addEventListener( 'keydown', helpShortcut );
    followLocation();
    // A direct paper or search link can open without laying out the map.
    if ( !page.value ) visited.add( mode.value );
} );
onBeforeUnmount( () => {
    visits.cancel();
    window.removeEventListener( 'pagehide', visits.cancel );
    window.removeEventListener( 'popstate', visits.cancel );
    window.removeEventListener( 'keydown', cancelVisit, true );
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
            :origin="page.galaxyOrigin ? 'galaxy' : mode"
            :key="page.key"
            :page="page"
            :data="data"
            :index="index"
            @open="openPage"
            @return="returnToMap"
        />
    </KeepAlive>
    <a v-if="!page" class="skip-link" href="#main-content" @click.prevent="main.focus()">
        Skip to workspace
    </a>

    <header
        :hidden="!!page || !!galaxyHash"
        class="masthead"
        :class="{ 'on-canvas': mode === 'reading' }"
    >
        <button
            v-if="mode === 'reading' && !mappedResults && data.papers.length"
            class="find-paper"
            title="Find papers"
            aria-controls="discovery-panel"
            @click="navigate( 'discovery' )"
        >
            <svg viewBox="0 0 24 24" width="18" height="18" aria-hidden="true">
                <circle cx="10" cy="10" r="7" />
                <path d="m15 15 6 6" />
            </svg>
            <span>Find papers</span>
        </button>
        <button
            v-if="mode === 'reading' && data.claims.length"
            class="find-results"
            :title="mappedResults ? 'Return to results' : 'Find results'"
            aria-controls="result-finder"
            @click="navigate( 'results' )"
        >
            <svg
                v-if="!mappedResults"
                viewBox="0 0 24 24"
                width="18"
                height="18"
                aria-hidden="true"
            >
                <path d="M4 5h16M4 12h16M4 19h10" />
            </svg>
            <span>{{ mappedResults ? '← Results' : 'Find results' }}</span>
        </button>
        <button
            v-if="mode === 'reading' && data.papers.length"
            ref="browseButton"
            class="browse-groups"
            aria-haspopup="dialog"
            aria-controls="atlas-help"
            :title="
                mappedResults ? 'Browse papers with matching results' : 'Browse map papers by group'
            "
            @click="openHelp( true )"
        >
            <svg viewBox="0 0 24 24" width="18" height="18" aria-hidden="true">
                <path d="M4 4h6v6H4zM14 4h6v6h-6zM4 14h6v6H4zM14 14h6v6h-6z" />
            </svg>
            <span v-if="mappedResults">
                <span class="map-result-count">
                    {{ resultCount }} {{ resultCount === 1 ? 'result' : 'results' }} in
                </span>
                {{ count }} {{ count === 1 ? 'paper' : 'papers' }}
            </span>
            <span v-else>
                {{ count }}
                <template v-if="!secondary">of {{ data.papers.length }}</template>
                {{ count === 1 ? 'paper' : 'papers' }}
            </span>
        </button>
        <a
            v-if="mode === 'reading' && data.papers.length && !mappedResults"
            class="read-all-papers"
            :href="readerHref()"
            @click.left.exact.prevent="openPage( readerHref(), $event.currentTarget )"
        >
            <svg viewBox="0 0 24 24" width="18" height="18" aria-hidden="true">
                <path d="M12 6C9 4 6 4 2 5v14c4-1 7-1 10 1 3-2 6-2 10-1V5c-4-1-7-1-10 1Zm0 0v14" />
            </svg>
            Read all papers
        </a>
        <button
            v-if="mappedResults"
            class="clear-matches"
            aria-label="Clear map highlights"
            @click="navigate( 'reading' )"
        >
            Clear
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

    <dialog
        id="packet-dialog"
        :class="{ 'galaxy-packet': galaxyHash && !page }"
        ref="packetDialog"
        aria-labelledby="packet-heading"
        @close="packetClosed"
    >
        <header class="help-heading">
            <h2 id="packet-heading">Research packet</h2>
            <form method="dialog"><button type="submit" autofocus>Close</button></form>
        </header>
        <div class="help-body" v-if="packetView">
            <ResearchPacket
                :rows="packet.saved.value"
                :catalog="rows"
                :initial-preview="packetView.preview"
                :temporary="packet.temporary.value"
                @cancel="packetDialog.close()"
                @add="packet.add"
                @open="openPacketResult"
                @remove="removeFromPacket"
                @clear="removeFromPacket()"
            />
        </div>
    </dialog>

    <dialog id="atlas-help" ref="help" aria-labelledby="atlas-help-title" :class="{ browsing }">
        <header class="help-heading">
            <h2 id="atlas-help-title">
                {{
                    browsing
                        ? mappedResults
                            ? 'Papers with matching results'
                            : 'Papers on the map'
                        : 'Atlas guide'
                }}
            </h2>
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
            <p v-if="mappedResults" class="map-filters">
                {{ describeResultFilters( searches.results ) }}
            </p>
            <div id="network-guide" :hidden="mode !== 'reading'"></div>
            <section id="workflow-guide" :hidden="mode !== 'workflow'">
                <h3>Research workflow</h3>
                <p>
                    Select a step to inspect the paper selection, citation records, or review
                    evidence.
                </p>
            </section>
            <section v-if="mode === 'results'" class="results-guide">
                <h3>Find results</h3>
                <p>
                    Search statements, assumptions, reviews, corrections, and evidence across all
                    papers on the map. Each result must match every search term. Expand a match to
                    see which passages contain each term.
                </p>
                <p>
                    Atlas confidence applies to the result version. External checks apply to the
                    paper.
                </p>
                <p>
                    Select a result to read the source and prepare an agent task. Export results
                    saves all matches as JSON.
                </p>
                <p>
                    Select Show on map to highlight every paper with a matching result. Select the
                    paper count to locate a match. Open a highlighted paper to see its matching
                    results and their sources.
                </p>
                <p>
                    Select Compare on two results to read them side by side. You can change the
                    search between selections. The comparison link includes both result versions.
                </p>
                <p>
                    Use Save to packet for one result. Use Select for packet to choose from all
                    matches. Select Papers only to work with one checkbox per paper.
                </p>
                <p>
                    Open Research packet to copy a synthesis prompt, download evidence as JSON, or
                    download the bibliography as BibTeX. Each publication appears once.
                </p>
                <p>
                    Select Open packet to review a saved packet or a results export. The Atlas
                    checks the versions in your browser. You choose which results to add.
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
                <p>
                    Select With external checks to find papers that other projects examined. Select
                    External checks to read the scope of each report.
                </p>
                <p>Export search results saves the matching records as a JSON file.</p>
            </section>
        </div>
        <div v-if="browsing && !mappedResults" class="help-links">
            <button v-if="!secondary" type="button" @click="setScope( true )">
                Include related papers
            </button>
            <a
                :href="readerHref()"
                @click.left.exact.prevent="openPage( readerHref(), browseButton )"
            >
                Read all papers
            </a>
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
            <button
                v-if="data.claims.length"
                type="button"
                @click="navigate( 'results' )"
                :aria-pressed="mode === 'results'"
                aria-controls="result-finder"
            >
                Find results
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
                    v-if="visited.has( 'reading' ) && data.papers.length"
                    ref="network"
                    :key="mappedResults ? mapHash : 'reading'"
                    :data="data"
                    :browsing="browsing"
                    :checks-for="index.checksFor"
                    :galaxy-hash="galaxyHash"
                    :planet-visit="planetVisit"
                    @galaxy-title="setGalaxyTitle"
                    :galaxy-matches="galaxyHash && mappedResults ? matches : undefined"
                    :secondary="mappedResults || secondary"
                    :match-counts="mappedResults ? matchCounts : undefined"
                    :memory="mappedResults ? resultMemory : memory"
                    @open-paper="openRecord"
                    @visit-galaxy="visitGalaxy"
                    @open-page="openFromGalaxy"
                    @open-connection="( link, trigger ) => openPage( linkHref( link.id ), trigger )"
                    @open-group="
                        ( bundle, enabled, trigger ) =>
                            openPage(
                                groupHref( bundle, mappedResults || secondary, enabled ),
                                trigger,
                            )
                    "
                    @set-scope="setScope"
                    @browse-papers="openHelp( true )"
                    @visible-papers="visiblePapers = $event"
                />
                <p v-else-if="!data.papers.length" class="atlas-loading" role="status">
                    This atlas has no public papers.
                </p>
            </section>
            <WorkflowPanel
                v-if="visited.has( 'workflow' )"
                v-show="mode === 'workflow'"
                :data="data"
                @open-paper="openRecord"
                @search="navigate( 'discovery' )"
            />
            <ResultFinder
                v-if="visited.has( 'results' )"
                v-show="mode === 'results'"
                ref="finder"
                v-model:filters="searches.results"
                :data="data"
                :rows="rows"
                :matches="matches"
                :papers="matchCounts.size"
                @open="openPage"
            />
            <DiscoveryPanel
                ref="discovery"
                v-model:filters="searches.discovery"
                :index="index"
                v-if="visited.has( 'discovery' )"
                v-show="mode === 'discovery'"
                :data="data"
                @open-paper="openRecord"
            />
        </div>
    </main>
</template>
