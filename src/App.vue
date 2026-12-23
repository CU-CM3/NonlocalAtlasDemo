<script setup>
import {
    computed,
    nextTick,
    onBeforeUnmount,
    onMounted,
    provide,
    reactive,
    ref,
    shallowReactive,
    shallowRef,
    watch,
} from 'vue';
import {
    describeResultFilters,
    emptyFilters,
    matrixHref,
    readSearchLocation,
    searchHref,
} from './search-location.js';
import { countResultsByPaper, findResults, indexResults, resultRowsKey } from './result-search.js';
import { matchesAddress } from './catalog.js';
import { createPacketSelection, packetKey } from './packet-selection.js';
import { AtlasPage, ResearchMap, ResearchPacket, WorkflowPanel } from './async-views.js';
import { galaxyTravel, historyWriter, requestedAddress } from './galaxy/travel.js';
import ResultFinder from '@/views/ResultFinder.vue';
import DiscoveryPanel from '@/views/DiscoveryPanel.vue';
import PaperNetwork from '@/components/PaperNetwork.vue';
import TheoremMatrixLink from '@/components/TheoremMatrixLink.vue';
import {
    createPageIndex,
    groupHref,
    isGalaxy,
    isPathReader,
    linkHref,
    paperHref,
    readerHref,
    readLocatedPaper,
} from '@/router/index.js';

const { data } = defineProps( { data: { type: Object, required: true } } );
const index = createPageIndex( data );
const { items } = index;
const page = shallowRef( null );
const article = ref( null );
const atlasTitle = document.title;
const scrollRestoration = history.scrollRestoration;
const returnPoints = {};
// Back can reach entries created before a reload. Keep new reader keys distinct.
let entry = Date.now();
const mode = ref( 'reading' );
const searches = reactive( { results: { ...emptyFilters }, discovery: { ...emptyFilters } } );
const matrix = shallowRef( null );
const resultOrigin = ref( '' );
function searchAddress( destination ) {
    return searchHref( destination, searches[ destination ], matrix.value );
}
const rows = computed( () => indexResults( data, index ) );
provide( resultRowsKey, rows );
const matches = computed( () => findResults( rows.value, searches.results ) );
const matchCounts = computed( () => countResultsByPaper( matches.value ) );
const network = ref( null );
const mapHash = ref( '' );
const galaxyHash = ref( '' );
const galaxyFull = ref( false );
const visits = historyWriter();
provide( requestedAddress, () => visits.pending() ?? galaxyHash.value );
const planetVisit = shallowRef( null );
let galaxyTitle = 'Galaxy';
function setGalaxyTitle( title ) {
    galaxyTitle = title;
    if ( !page.value && galaxyHash.value ) document.title = title + ' · ' + atlasTitle;
}
const mappedResults = computed( () => readSearchLocation( mapHash.value )?.mode === 'resultMap' );
function lookupResults( address ) {
    const list = mappedResults.value ? matches.value : rows.value;
    const scope = mappedResults.value ? searches.results : emptyFilters;
    return list
        .filter( ( row ) => matchesAddress( row, address ) )
        .map( ( result ) => ( { result, href: matrixHref( result, scope ) } ) );
}
// Opening a result map must not overwrite the subgraph or camera on the
// paper map. Use the same scope for its counts and trips into Galaxy.
const memory = shallowReactive( {} );
const resultMemory = shallowRef( shallowReactive( {} ) );
const mapMemory = computed( () => ( mappedResults.value ? resultMemory.value : memory ) );
function resultTitle() {
    if ( matrix.value && searches.results.section === 'theory' )
        return 'Theorem matrix · ' + atlasTitle;
    return ( matrix.value ? 'Result matrix' : 'Find results' ) + ' · ' + atlasTitle;
}
watch(
    () => searchAddress( mode.value ),
    ( href ) => {
        if ( !href || page.value || readSearchLocation( location.hash )?.mode !== mode.value ) return;
        if ( mode.value === 'results' ) document.title = resultTitle();
        // A held arrow key can change the selection faster than WebKit
        // permits history writes. Keep the latest address in the same entry.
        visits.cancel();
        if ( href !== location.hash )
            visits.write( 1, () => history.replaceState( history.state, '', href ), href );
    },
);
function changePath( href ) {
    if ( page.value?.kind !== 'paths' || !isPathReader( href ) ) return;
    page.value = { ...page.value, hash: href };
    visits.write( 1, () => history.replaceState( history.state, '', href ), href );
}
function finishSelection() {
    const href = visits.pending();
    const selected = page.value?.kind === 'paths' ? page.value.hash : searchAddress( mode.value );
    if ( href && href === selected && visits.cancel() ) history.replaceState( history.state, '', href );
}
const visited = reactive( new Set() );
const finder = ref( null );
const secondary = ref( true );
const visiblePapers = computed( () => mapMemory.value.visible ?? data.papers );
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
const packet = createPacketSelection( rows, 'nonlocal-atlas:packet:' + location.pathname );
const packetDialog = ref( null );
const packetView = shallowRef( null );
let packetTrigger;
provide( packetKey, { ...packet, show: showPacket } );

async function showPacket( trigger, preview = null ) {
    // WebKit can open a dialog from a tap without focusing the button.
    // Give the native dialog the correct element to restore on close.
    trigger.focus( { preventScroll: true } );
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
    else if ( packetTrigger?.isConnected && packetTrigger.closest( '.paper-galaxy, .path-reader' ) )
        packetTrigger.focus();
    else finder.value?.focusSearch();
}

function packetClosed() {
    if ( !packetDialog.value?.open ) packetView.value = null;
}

async function openHelp( showPapers = false, trigger ) {
    trigger?.focus( { preventScroll: true } );
    browsing.value = showPapers;
    await nextTick();
    help.value.showModal();
    help.value.querySelector( '.help-body' ).scrollTop = 0;
    if ( showPapers && matchMedia( '(pointer: fine)' ).matches )
        help.value.querySelector( '#map-paper-search' )?.focus();
}

function helpShortcut( event ) {
    if ( page.value || galaxyHash.value ) return;
    const browse =
        event.key === '/' &&
        ( mode.value === 'results' || ( mode.value === 'reading' && data.papers.length ) );
    if (
        ( !browse && event.key !== '?' ) ||
        event.ctrlKey ||
        event.metaKey ||
        event.altKey ||
        event.isComposing
    )
        return;
    if (
        event.target.closest( 'input, textarea, select, [contenteditable="true"]' ) ||
        document.querySelector( 'dialog[open]' )
    )
        return;
    event.preventDefault();
    if ( browse && mode.value === 'results' ) return finder.value.focusSearch();
    openHelp( !!browse );
}

// During a rapid sequence, Escape cancels the last uncommitted visit
// before the map can also move up a level. Leave editor keys to the control.
function cancelVisit( event ) {
    if (
        event.key === 'Escape' &&
        galaxyHash.value &&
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
            ? destination === 'results'
                ? resultTitle()
                : 'Paper search · ' + atlasTitle
            : atlasTitle;
    const point = returnPoints[ destination ];
    if ( restoreOpener && point?.trigger?.isConnected && point.hash === location.hash ) {
        window.scrollTo( 0, point.y );
        point.trigger.focus( { preventScroll: true } );
        // Search results can wrap onto more lines while the reader is away.
        if ( destination === 'results' )
            point.trigger.scrollIntoView( { block: 'nearest', inline: 'nearest' } );
        return;
    }
    main.value.focus( { preventScroll: true } );
    window.scrollTo( 0, 0 );
    if ( destination === 'discovery' ) discovery.value.focusSearch();
    if ( destination === 'results' ) finder.value.focusView();
}

function navigate( destination ) {
    finishSelection();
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
        const href = searchAddress( destination ) || location.pathname + location.search;
        resultOrigin.value = '';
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
    finishSelection();
    if ( href === location.hash && page.value ) return;
    if ( readSearchLocation( href )?.mode === 'results' ) {
        const origin = page.value
            ? page.value.kind === 'paths'
                ? 'Result paths'
                : 'Paper'
            : galaxyHash.value
              ? 'Galaxy'
              : mode.value === 'results'
                ? 'Previous search'
                : 'Paper map';
        if ( page.value && !history.state?.origin )
            history.replaceState( { ...history.state, origin: mode.value }, '' );
        if ( origin === 'Paper map' )
            returnPoints.reading = { trigger, y: window.scrollY, hash: location.hash };
        history.pushState( { mode: 'results', resultOrigin: origin }, '', href );
        followLocation( { openSearch: true } );
        return;
    }
    if ( isGalaxy( href ) ) {
        if ( !page.value && mode.value === 'results' ) {
            returnPoints.results = { trigger, y: window.scrollY, hash: location.hash };
        }
        // A reader can follow references beyond their selected subgraph. Expand only the
        // galaxy for that trip, so both original maps retain the user's selection.
        const members = page.value?.paper
            ? [ page.value.paper ]
            : page.value?.kind === 'comparison' && page.value.results
              ? page.value.results.map( ( row ) => row.paper )
              : page.value?.endpoints || data.papers;
        const visible = new Set( visiblePapers.value.map( ( paper ) => paper.id ) );
        const fullGalaxy = members.some( ( paper ) => !visible.has( paper.id ) );
        // The same result-path address can name different intermediate
        // results in a subgraph and in the complete Atlas.
        const samePathScope =
            page.value?.kind !== 'paths' || !fullGalaxy || history.state?.fullGalaxy;
        if ( href === page.value?.galaxyOrigin && history.state?.depth && samePathScope )
            return returnToMap();
        const state = { mode: 'reading', baseMap: mapHash.value, fullGalaxy };
        if (
            page.value?.kind === 'paths' ||
            ( !page.value && mode.value === 'results' && matrix.value )
        )
            state.galaxyReturn = { href: location.hash, depth: 1, direct: true };
        history.pushState( state, '', href );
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
            fullGalaxy: page.value ? history.state?.fullGalaxy : galaxyFull.value,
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

async function followLocation( { openSearch = false } = {} ) {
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
        // Keep an independent entry when a paper updates the selected result in place.
        if ( [ 'reader', 'paths', 'paper' ].includes( record.kind ) && history.state?.entry == null )
            history.replaceState( { ...history.state, entry: ++entry }, '' );
        if ( history.state?.origin ) mode.value = history.state.origin;
        else if ( record.kind === 'comparison' || record.kind === 'paths' ) mode.value = 'results';
        // Keep the search in browser history. A copied paper link stays independent of the search.
        const sourceMap = history.state?.sourceMap;
        const source = sourceMap && readSearchLocation( sourceMap );
        if ( record.paper && !record.claimId && source?.mode === 'resultMap' ) {
            record.mapMatches = findResults( rows.value, source.filters ).filter(
                ( row ) => row.paper.id === record.paper.id,
            );
            record.mapFilters = describeResultFilters( source.filters );
        }
        page.value = {
            ...record,
            sourceMap,
            galaxyOrigin: history.state?.galaxyOrigin,
            // The reader and the path controls update a bookmark in place.
            key:
                ( record.kind === 'paper'
                    ? paperHref( record.paper.id )
                    : [ 'reader', 'paths' ].includes( record.kind )
                      ? '#' + record.kind
                      : location.hash ) +
                ':' +
                ( history.state?.entry ?? 0 ),
            previous: history.state?.previous,
        };
        document.title = record.title + ' · ' + atlasTitle;
        return;
    }
    page.value = null;
    planetVisit.value = typeof origin?.href === 'string' && isGalaxy( origin.href ) ? origin : null;
    const leavingGalaxy = !galaxy && !!galaxyHash.value;
    const full = !!( galaxy && history.state?.fullGalaxy );
    const withinGalaxy = galaxy && galaxyHash.value && !returning && full === galaxyFull.value;
    galaxyHash.value = galaxy ? location.hash : '';
    galaxyFull.value = full;
    if ( withinGalaxy && base === mapHash.value ) return;
    const previousMap = mapHash.value;
    mapHash.value = resultMap || located ? base : '';
    if ( resultMap && resultMemory.value.hash !== base )
        resultMemory.value = shallowReactive( { hash: base } );
    if ( located && items.get( located ).tier !== 'core' ) secondary.value = true;
    if ( search ) {
        const filters = searches[ resultMap ? 'results' : search.mode ];
        Object.assign( filters, search.filters );
        if ( !search.filters.area ) delete filters.area;
        if ( !search.filters.linkedOnly ) delete filters.linkedOnly;
        if ( !search.filters.connection ) delete filters.connection;
    }
    if ( search?.mode === 'results' ) {
        matrix.value = search.matrix || null;
        resultOrigin.value = history.state?.resultOrigin || '';
    }
    const destination =
        galaxy || mapHash.value
            ? 'reading'
            : search?.mode || history.state?.mode || ( returning ? mode.value : 'reading' );
    const resume = returning && destination === mode.value && previousMap === mapHash.value;
    const returnToMapControl =
        mode.value === 'results' && destination === 'reading' && resultOrigin.value === 'Paper map';
    await showMode(
        destination,
        !openSearch &&
            ( resume ||
                returnToMapControl ||
                ( ( !!previousMap || leavingGalaxy ) && destination === 'results' ) ),
    );
    if ( planetVisit.value && !returning && !page.value && !galaxyHash.value )
        return network.value?.locateFromGalaxy( planetVisit.value );
    if ( located && !galaxy && !resume && !page.value && mapHash.value === location.hash )
        network.value?.locatePaper( located );
}

function returnToMap() {
    finishSelection();
    if ( history.state?.depth ) return history.go( -history.state.depth );
    const href = searchAddress( mode.value ) || location.pathname + location.search;
    history.replaceState( { mode: mode.value }, '', href );
    followLocation();
}

function leaveSearch() {
    if ( mode.value === 'results' && resultOrigin.value ) history.back();
    else navigate( 'reading' );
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
            @replace-path="changePath"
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
            <span v-if="mappedResults">
                ←
                <span class="return-label">Results</span>
            </span>
            <span v-else>Find results</span>
        </button>
        <a
            v-if="mode === 'reading' && data.kernel"
            class="lean-library-link"
            href="./?lean="
            title="Lean library"
            aria-label="Lean library"
        >
            <svg viewBox="0 0 24 24" width="18" height="18" aria-hidden="true">
                <path d="M7 7l-5 5 5 5m10-10 5 5-5 5M14 4l-4 16" />
            </svg>
            <span>Lean</span>
        </a>
        <TheoremMatrixLink
            v-if="data.claims.length && !galaxyHash"
            :hidden="mode !== 'reading'"
            @open="openPage"
        />
        <button
            v-if="mode === 'reading' && data.papers.length"
            ref="browseButton"
            class="browse-groups"
            aria-keyshortcuts="/"
            aria-haspopup="dialog"
            aria-controls="atlas-help"
            :title="
                mappedResults
                    ? 'Browse papers with matching results (/)'
                    : 'Browse map papers by group (/)'
            "
            @click="openHelp( true, $event.currentTarget )"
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
                <span v-if="!secondary" class="count-total">of {{ data.papers.length }}</span>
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
            @click="leaveSearch"
        >
            ← {{ mode === 'results' && resultOrigin ? resultOrigin : 'Paper map' }}
        </button>
        <button
            type="button"
            id="help-trigger"
            @click="openHelp( false, $event.currentTarget )"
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
                    Try N3 for a paper, N3 T4 for one result, or #T4 across papers. Put an ID in
                    quotes to search the text. Expand a match to see each term in context.
                </p>
                <p>
                    Theorem matrix opens all theory results directly from 2D, 3D or Galaxy. The
                    matrix groups results by area and paper. T means theory. N means numerical work.
                    Use the arrow keys to select a result. Show on map highlights matching papers.
                </p>
                <h3>Follow connections</h3>
                <p>
                    Use the Connection filter. A blue border marks a text mention in the same paper.
                    A diamond marks a cross-paper link. Select the result to see its partners in
                    amber.
                </p>
                <p>
                    Open Result paths to find the shortest routes across the full Atlas. Read the
                    source for each step or select Galaxy to see the planets. Each assessment
                    applies to one result version. External checks apply to the paper.
                </p>
                <h3>Compare and save</h3>
                <p>
                    Select Compare on two results. You can search between selections. Export results
                    saves all matches as JSON. It includes links and passages when both results
                    match.
                </p>
                <p>
                    Save one result with Save to packet. Use Select for packet to choose several.
                    Open the packet to import a path or results, copy a research prompt, or download
                    evidence and BibTeX references.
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
                    :full-galaxy="galaxyFull"
                    :planet-visit="planetVisit"
                    @galaxy-title="setGalaxyTitle"
                    :galaxy-matches="galaxyHash && mappedResults ? matches : undefined"
                    :secondary="mappedResults || secondary"
                    :match-counts="mappedResults ? matchCounts : undefined"
                    :lookup-results="lookupResults"
                    :memory="mapMemory"
                    @open-paper="openRecord"
                    @visit-galaxy="visitGalaxy"
                    @open-page="openFromGalaxy"
                    @show-result="openPage"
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
                    @visible-papers="mapMemory.visible = $event"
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
                v-model:matrix="matrix"
                :data="data"
                :index="index"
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
