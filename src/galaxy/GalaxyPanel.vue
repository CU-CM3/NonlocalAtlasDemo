<script setup>
import { computed, inject, nextTick, ref, watch } from 'vue';
import { paperHref, pathReaderHref } from '../router/index.js';
import { resultRowsKey } from '../result-search.js';
import { resultCaption } from '../result-numbers.js';
import { readingGraph, fullPathOption } from '../path-reader.js';
import { matrixHref } from '../search-location.js';
import { relationTypes } from '../paper-relations.js';
import { countLabel, nearbyLinks } from './atlas.js';
import {
    bridgePath,
    checkPath,
    mapPath,
    planetPath,
    resultOrbitHref,
    yearPath,
} from './location.js';
import { alternateStop, resultGraph } from './resultPaths.js';
import MapIcon from './MapIcon.vue';
import SurfaceDetails from './SurfaceDetails.vue';
import BuildingLocations from './BuildingLocations.vue';
import RouteList from './RouteList.vue';
import PinControls from './PinControls.vue';
import { loadPinPanel, pinPanel } from './pinPanel.js';
import LinkFilters from './LinkFilters.vue';
import RouteRecord from './RouteRecord.vue';
import PathRecord from './PathRecord.vue';
import CitationPanel from './CitationPanel.vue';
import ResultChecks from './ResultChecks.vue';
import ResultsInLinks from './ResultsInLinks.vue';
import ResultPathPanel from './ResultPathPanel.vue';
import SavedResults from './SavedResults.vue';
import TextMentions from './TextMentions.vue';
import BridgePanel from './BridgePanel.vue';
import TopicPanel from './TopicPanel.vue';
import NeighborList from './NeighborList.vue';
import TimelinePanel from './TimelinePanel.vue';
import PaperAuthors from './PaperAuthors.vue';
import PlanPanel from './PlanPanel.vue';
import PlanetPortrait from './PlanetPortrait.vue';
import { buildingCounts } from './planetSizes.js';

const props = defineProps( {
    view: Object,
    atlas: Object,
    routes: Object,
    notes: Array,
    enabled: Set,
    showLinks: Boolean,
    selection: Object,
    drawn: Number,
    fitted: Boolean,
    peer: String,
    farPlots: Set,
    showArrows: Boolean,
    expanded: Boolean,
    locatable: Boolean,
} );
const emit = defineEmits( [
    'close',
    'visit',
    'open',
    'preview',
    'links',
    'pin',
    'fit-pair',
    'highlight',
    'mark',
    'experiment',
    'locations',
    'matrix',
    'toggle-arrows',
    'locate',
    'toggle-type',
    'expand',
    'expand-map',
    'skip',
    'pick',
    'compare',
] );
const panel = ref( null );
const heading = ref( null );
const mapButton = ref( null );
const sources = ref( null );
const catalog = inject( resultRowsKey );
const branch = computed( () => {
    const { resultPath: path, resultStop: stop } = props.view;
    if ( stop === undefined || path.count < 2 ) return;
    const next = alternateStop( resultGraph( props.atlas ), path, stop );
    if ( !next ) return;
    const target = next.row.key + ' · ' + resultCaption( next.row.site );
    return {
        href: resultOrbitHref( next.path, next.stop ),
        label: 'Path ' + path.option + '/' + path.count,
        title: 'Switch to path ' + next.path.option + ' and show ' + target,
    };
} );
const reader = computed( () => {
    const { resultPath: path, resultStop } = props.view;
    if ( !path ) return;
    const { atlas } = props;
    const option =
        atlas.planets.size === atlas.catalogIds.length
            ? path.option
            : fullPathOption(
                  readingGraph( catalog.value ),
                  path.nodes.map( ( row ) => row.site ),
              );
    const at = option && path.nodes[ resultStop ];
    return {
        href: pathReaderHref( path.start.site, path.end.site, option, at?.site ),
        label: option ? 'Sources' : 'Shorter path',
        title: !option
            ? 'Find a shorter path in the full Atlas'
            : at
              ? 'Read path sources at ' + at.key
              : 'Read path sources',
    };
} );
// A hover preview does not need the source cards. If the optional panel
// fails to load, the same records are still available in the route list.
watch(
    () => props.selection?.origin,
    ( origin ) => {
        if ( origin ) loadPinPanel();
    },
    { immediate: true },
);
const links = computed( () => nearbyLinks( props.routes, props.view ) );
const isSystem = computed( () => props.view.level === 'system' );
const areaMatrix = computed( () => matrixHref( null, { area: props.view.system.name } ) );
const systemRows = computed(
    () => props.view.system?.planets.map( ( planet ) => ( { planet, ...buildingCounts( planet ) } ) ) || [],
);
const isPlanet = computed( () => !!props.view.planet );
const mixed = computed( () => {
    const { theory, numerical } = buildingCounts( props.view.planet );
    return theory > 0 && numerical > 0;
} );
const listing = computed(
    () =>
        !props.view.link &&
        ( props.showLinks || props.view.level === 'galaxy' || !!props.view.bridge ),
);
const title = computed( () => {
    const { planet, system, second, link, trace, checks } = props.view;
    if ( props.view.pinned ) return 'Pinned links for ' + props.view.pinned.join( ' and ' );
    if ( props.view.collection ) return 'Saved results';
    if ( props.view.topic ) return props.view.topic.label;
    if ( props.view.mention ) return 'Text mentions on ' + planet.id;
    if ( props.view.measure ) return 'Building locations on ' + planet.id;
    if ( props.view.timeline ) return 'Timeline · ' + props.view.year;
    if ( checks ) return system?.name || 'Result checks';
    if ( props.view.resultPath ) {
        const { start, end } = props.view.resultPath;
        return start.key + ' to ' + end.key;
    }
    if ( props.view.linked ) return 'Results in links for ' + props.view.linked.origin.key;
    if ( trace ) return 'Path from ' + props.view.from + ' to ' + props.view.to;
    if ( props.view.citations )
        return 'Shared citations for ' + props.view.from + ' and ' + props.view.to;
    if ( link ) return relationTypes[ link.type ].label;
    if ( planet ) return planet.name;
    if ( second ) return 'Between systems';
    return system?.name || 'Connections';
} );
const tag = computed( () =>
    props.view.mention
        ? 'Text mentions'
        : props.view.collection
          ? 'Research packet'
          : props.view.timeline
            ? 'Publication year'
            : props.view.checks
              ? 'Result map'
              : {
                    galaxy: 'Routes',
                    bridge: 'Paper links',
                    link: 'Paper link',
                    path: 'Reading path',
                    'result-path': 'Result path',
                    topic: 'Shared topics',
                    citations: 'Shared citations',
                    linked: 'Results in links',
                    system: 'Star system',
                    surface: props.view.measure ? 'Surface distance' : 'Paper',
                    neighbors: props.view.plan ? 'Flight plan' : 'Paper links',
                }[ props.view.level ],
);
const crossCount = computed( () =>
    props.routes.bundles.reduce( ( n, bundle ) => n + bundle.links.length, 0 ),
);
const internal = computed(
    () =>
        links.value.filter(
            ( link ) =>
                props.view.system.paperIds.includes( link.from ) &&
                props.view.system.paperIds.includes( link.to ),
        ).length,
);
const controls = 'button, select, a, summary, input';
function remember() {
    const body = panel.value;
    if ( !body ) return;
    const scroll = body.scrollTop;
    const control = [ ...body.querySelectorAll( controls ) ].indexOf( document.activeElement );
    const open = [ ...body.querySelectorAll( 'details' ) ].flatMap( ( node, i ) => ( node.open ? [ i ] : [] ) );
    if ( sources.value === document.activeElement ) return { scroll, open, sources: true };
    if ( props.view.highlight ) {
        const { section, status, basis, matchesOnly } = props.view.highlight;
        return { scroll, control, open, highlight: { section, status, basis, matchesOnly } };
    }
    // A path can start partway down the list, so zero is also a saved
    // position when the reader has scrolled back to the controls.
    if ( scroll || control >= 0 || open.length || props.view.resultStop !== undefined )
        return { scroll, control, open };
}
async function focus( position ) {
    const body = panel.value;
    if ( position?.open && props.selection?.origin && pinPanel.value === undefined ) {
        // The positions of the controls include expanded source locations.
        await loadPinPanel();
        await nextTick();
        if ( !body?.isConnected || !props.selection?.origin ) return;
    }
    if ( position?.open && body ) {
        const details = body.querySelectorAll( 'details' );
        for ( const i of position.open ) {
            const row = details[ i ];
            if ( !row || row.open ) continue;
            // Formula rows add their content on the first toggle. Wait for
            // that content before we restore a position below the row.
            if ( row.classList.contains( 'result-note' ) )
                row.addEventListener(
                    'toggle',
                    () =>
                        nextTick( () => {
                            if ( body.isConnected && row.open ) body.scrollTop = position.scroll;
                        } ),
                    { once: true },
                );
            row.open = true;
        }
        body.scrollTop = position.scroll;
        if ( position.mapKey ) return;
        const control = position.sources
            ? sources.value
            : body.querySelectorAll( controls )[ position.control ];
        if ( control && !control.disabled && control.getClientRects().length ) {
            control.focus( { preventScroll: true } );
            return;
        }
    }
    if ( !position?.mapKey ) heading.value?.focus( { preventScroll: true } );
}
function open( href, trigger ) {
    emit( 'open', href, trigger );
}
function locate( event, space ) {
    // Restore this button even in browsers that do not focus it on a tap.
    event.currentTarget.focus( { preventScroll: true } );
    emit( 'locate', space );
}
watch(
    listing,
    () => {
        if ( panel.value ) panel.value.scrollTop = 0;
    },
    { flush: 'post' },
);
watch(
    () => props.selection?.ids.join( '/' ),
    async () => {
        const current = document.activeElement;
        const inside = panel.value?.contains( current );
        await nextTick();
        if ( !panel.value ) return;
        panel.value.scrollTop = 0;
        // Choosing a row replaces the list. Keep keyboard navigation at the
        // selected paper and leave map focus alone after a planet selection.
        if ( inside && !current.isConnected && document.activeElement === document.body )
            panel.value
                .querySelector( '.pin-controls select:last-of-type' )
                ?.focus( { preventScroll: true } );
    },
);
defineExpose( {
    focus,
    remember,
    focusMapButton: () => mapButton.value?.focus( { preventScroll: true } ),
    showPassage() {
        const quote = panel.value?.querySelector( '[data-mention-field]' );
        quote?.focus( { preventScroll: true } );
        quote?.scrollIntoView( { block: 'start' } );
    },
} );
</script>

<template>
    <section
        class="galaxy-panel"
        :class="{ 'with-result': view.site && !listing }"
        :aria-label="title"
    >
        <div class="rail-header">
            <button
                v-if="branch"
                type="button"
                ref="heading"
                class="switch-branch"
                :title="branch.title"
                :aria-label="branch.label + '. ' + branch.title"
                @click="emit( 'visit', branch.href )"
            >
                {{ branch.label }}
                <MapIcon name="next" />
            </button>
            <span v-else tabindex="-1" ref="heading" class="section-tag">
                {{ selection?.origin ? 'Pinned links' : tag }}
                <span class="sr-only">· {{ title }}</span>
            </span>
            <a
                v-if="reader"
                ref="sources"
                class="path-source-link"
                :href="reader.href"
                :aria-label="reader.title"
                :title="reader.title"
                @click.left.exact.prevent="open( reader.href, $event.currentTarget )"
            >
                <MapIcon name="book" />
                <span>{{ reader.label }}</span>
            </a>
            <button
                ref="mapButton"
                class="icon-button expand-map"
                type="button"
                aria-label="Expand map"
                title="Expand map"
                @click="emit( 'expand-map' )"
            >
                <MapIcon name="maximize" />
            </button>
            <button
                class="icon-button expand"
                type="button"
                :aria-label="expanded ? 'Reduce panel' : 'Expand panel'"
                :aria-expanded="expanded"
                @click="emit( 'expand' )"
            >
                <MapIcon :name="expanded ? 'collapse' : 'expand'" />
            </button>
            <button
                class="icon-button"
                type="button"
                aria-label="Close panel"
                @click="emit( 'close' )"
            >
                <MapIcon name="close" />
            </button>
        </div>
        <button type="button" class="key-jump" @click="emit( 'skip' )">Skip to map controls</button>
        <div ref="panel" class="rail-body" tabindex="0">
            <PlanPanel
                v-if="view.plan"
                :atlas="atlas"
                :view="view"
                :peer="peer"
                @visit="emit( 'visit', $event )"
                @preview="emit( 'preview', $event )"
            >
                <LinkFilters
                    rail
                    label="Filter flight links"
                    :enabled="enabled"
                    :locked="view.plan.locked"
                    @toggle="emit( 'toggle-type', $event )"
                />
            </PlanPanel>
            <SavedResults
                v-else-if="view.collection"
                :atlas="atlas"
                :view="view"
                :peer="peer"
                @visit="emit( 'visit', $event )"
                @preview="emit( 'preview', $event )"
            />
            <TopicPanel
                v-else-if="view.topic"
                :atlas="atlas"
                :topic="view.topic"
                :links="links"
                :show-links="showLinks"
                :enabled="enabled"
                @visit="emit( 'visit', $event )"
                @preview="emit( 'preview', $event )"
                @links="emit( 'links', $event )"
            >
                <LinkFilters
                    rail
                    label="Filter topic links"
                    :enabled="enabled"
                    @toggle="emit( 'toggle-type', $event )"
                />
            </TopicPanel>
            <TimelinePanel
                v-else-if="view.timeline"
                :view="view"
                :atlas="atlas"
                :links="links"
                :show-links="showLinks"
                @visit="emit( 'visit', $event )"
                @links="emit( 'links', $event )"
                @preview="emit( 'preview', $event )"
            >
                <LinkFilters
                    rail
                    label="Filter timeline links"
                    :enabled="enabled"
                    @toggle="emit( 'toggle-type', $event )"
                />
            </TimelinePanel>
            <ResultChecks
                v-else-if="view.checks"
                :checks="view.checks"
                :network="atlas.network"
                :mention-planets="atlas.mentionPlanets"
                :system="view.system"
                @visit="emit( 'visit', $event )"
                @preview="emit( 'preview', $event )"
            />
            <ResultPathPanel
                v-else-if="view.resultPath"
                :atlas="atlas"
                :path="view.resultPath"
                :stop="view.resultStop"
                @visit="emit( 'visit', $event )"
                @preview="emit( 'preview', $event )"
            />
            <ResultsInLinks
                v-else-if="view.linked"
                :network="atlas.network"
                :origin="view.linked.origin"
                :target="view.linked.target"
                @open="open"
                @visit="emit( 'visit', $event )"
                @preview="emit( 'preview', $event )"
            />
            <BuildingLocations
                v-else-if="view.measure"
                :measure="view.measure"
                :landed="view.landed"
                :planet="view.planet"
                :atlas="atlas"
                @open="open"
                @visit="emit( 'visit', $event )"
                @locations="emit( 'locations' )"
            />
            <TextMentions
                v-else-if="view.mention"
                :landed="view.landed"
                :planets="atlas.mentionPlanets"
                :planet="view.planet"
                :pair="view.mention"
                @open="open"
                @visit="emit( 'visit', $event )"
                @preview="emit( 'preview', $event )"
            />
            <RouteRecord
                v-else-if="view.link"
                :key="view.link.id"
                :atlas="atlas"
                :link="view.link"
                :links="links"
                :ends="view.ends"
                @open="open"
                @visit="emit( 'visit', $event )"
            />
            <CitationPanel
                v-else-if="view.citations"
                :view="view"
                @visit="emit( 'visit', $event )"
                @preview="emit( 'preview', $event )"
            />
            <PathRecord
                v-else-if="view.trace"
                :atlas="atlas"
                :view="view"
                @preview="emit( 'preview', $event )"
                @visit="emit( 'visit', $event )"
                @pick="emit( 'pick' )"
            >
                <LinkFilters
                    rail
                    label="Filter this path"
                    :enabled="enabled"
                    @toggle="emit( 'toggle-type', $event )"
                />
            </PathRecord>
            <template v-else>
                <div v-if="isPlanet" class="paper-id">
                    {{ view.planet.id }} · {{ view.planet.paper.year }}
                    <template v-if="view.planet.paper.tier === 'core'">· Core paper</template>
                </div>
                <h2 v-if="!selection?.origin">{{ title }}</h2>
                <template v-if="isPlanet && !view.neighbors">
                    <p v-if="!view.site" class="paper-name">{{ view.planet.paper.title }}</p>
                    <PaperAuthors
                        v-if="!view.site"
                        :atlas="atlas"
                        :planet="view.planet"
                        :enabled="enabled"
                        @visit="emit( 'visit', $event )"
                    />
                    <div class="planet-actions" :class="{ mixed }">
                        <a
                            class="paper-action"
                            :href="paperHref( view.planet.id )"
                            @click.left.exact.prevent="
                                open( paperHref( view.planet.id ), $event.currentTarget )
                            "
                        >
                            <MapIcon name="book" />
                            Open paper
                        </a>
                        <button
                            v-if="atlas.planets.size > 1"
                            class="paper-action compare-paper"
                            type="button"
                            aria-label="Compare papers"
                            aria-haspopup="dialog"
                            @click="emit( 'compare' )"
                        >
                            <MapIcon name="compare" />
                            Compare
                        </button>
                        <button
                            v-if="mixed"
                            class="paper-action cross-sections"
                            type="button"
                            data-section-distances
                            aria-label="T × N · Compare theory and experiments"
                            title="Compare theory with experiments and methods on this planet"
                            aria-haspopup="dialog"
                            @click="emit( 'matrix' )"
                        >
                            <MapIcon name="sections" />
                            T × N
                        </button>
                    </div>
                </template>
                <p class="subtle" v-if="isSystem">
                    Earlier papers have smaller orbits. Larger planets have more results. A ring
                    marks a core paper.
                </p>
                <div v-if="isSystem" class="planet-actions system-actions">
                    <button
                        class="paper-action"
                        type="button"
                        aria-label="View result checks"
                        @click="emit( 'visit', checkPath( 'all', '', view.system ) )"
                    >
                        <MapIcon name="checks" />
                        Checks
                    </button>
                    <a
                        class="paper-action system-matrix"
                        :href="areaMatrix"
                        :aria-label="'Result matrix for all papers in ' + view.system.name"
                        title="View all Atlas results in this research area"
                        @click.left.exact.prevent="open( areaMatrix, $event.currentTarget )"
                    >
                        <MapIcon name="sections" />
                        Matrix
                    </a>
                    <button
                        class="paper-action system-timeline"
                        type="button"
                        @click="
                            emit(
                                'visit',
                                yearPath(
                                    view.system.planets.at( -1 ).paper.year,
                                    enabled,
                                    view.system,
                                ),
                            )
                        "
                    >
                        <MapIcon name="timeline" />
                        Timeline
                    </button>
                </div>
                <div
                    v-if="isSystem || isPlanet"
                    class="mode-tabs"
                    role="group"
                    aria-label="Panel contents"
                >
                    <button type="button" :aria-pressed="!showLinks" @click="emit( 'links', false )">
                        {{ isPlanet ? 'Surface' : 'Papers' }}
                        <span>
                            {{ isPlanet ? view.planet.sites.length : view.system.planets.length }}
                        </span>
                    </button>
                    <button type="button" :aria-pressed="showLinks" @click="emit( 'links', true )">
                        Links
                        <span>{{ links.length }}</span>
                    </button>
                </div>
                <template v-if="listing">
                    <PinControls
                        v-if="view.level === 'galaxy'"
                        :atlas="atlas"
                        :selection="selection"
                        @pin="emit( 'pin', $event )"
                    />
                    <LinkFilters
                        v-if="!selection?.origin || pinPanel === null"
                        rail
                        label="Filter links"
                        :enabled="enabled"
                        @toggle="emit( 'toggle-type', $event )"
                    />
                    <component
                        v-if="selection?.origin && pinPanel"
                        :is="pinPanel"
                        :atlas="atlas"
                        :selection="selection"
                        :enabled="enabled"
                        :drawn="drawn"
                        :fitted="fitted"
                        :peer="peer"
                        @pin="emit( 'pin', $event )"
                        @fit-pair="emit( 'fit-pair' )"
                        @toggle="emit( 'toggle-type', $event )"
                        @visit="emit( 'visit', $event )"
                        @preview="emit( 'preview', $event )"
                    />
                    <p v-else-if="selection?.origin" class="subtle" role="status">
                        <template v-if="pinPanel === null">
                            The source cards did not load. Select a link to read its sources.
                        </template>
                        <template v-else>Loading link sources…</template>
                    </p>
                    <NeighborList
                        v-else-if="view.neighbors"
                        :view="view"
                        :peer="peer"
                        :atlas="atlas"
                        :enabled="enabled"
                        @visit="emit( 'visit', $event )"
                        @preview="emit( 'preview', $event )"
                    />
                    <BridgePanel
                        v-else-if="view.bridge"
                        :atlas="atlas"
                        :view="view"
                        :notes="notes"
                        @visit="emit( 'visit', $event )"
                    />
                    <details
                        v-else-if="view.level === 'galaxy' && routes.bundles.length"
                        class="cross-list"
                    >
                        <summary>Between systems · {{ countLabel( crossCount, 'link' ) }}</summary>
                        <button
                            v-for="pair in routes.bundles"
                            :key="pair.key"
                            type="button"
                            @click="emit( 'visit', bridgePath( pair.first, pair.second, enabled ) )"
                            @pointerenter="emit( 'preview', 'b-' + pair.key )"
                            @pointerleave="emit( 'preview', '' )"
                            @focus="emit( 'preview', 'b-' + pair.key )"
                            @blur="emit( 'preview', '' )"
                        >
                            <span>
                                <span :style="{ color: pair.first.color }">
                                    {{ pair.first.name }}
                                </span>
                                <br />
                                <span :style="{ color: pair.second.color }">
                                    {{ pair.second.name }}
                                </span>
                            </span>
                            <small>{{ pair.links.length }}</small>
                            <MapIcon name="next" />
                        </button>
                    </details>
                    <p v-if="isSystem" class="subtle">
                        {{ countLabel( internal, 'link' ) }} within this system ·
                        {{ links.length - internal }} to other systems
                    </p>
                    <p v-else-if="view.level === 'galaxy' && !selection?.origin" class="subtle">
                        {{ countLabel( links.length, 'paper link' ) }} ·
                        {{ links.length - crossCount }} within systems
                    </p>
                    <RouteList
                        v-if="
                            ( !selection?.origin || pinPanel === null ) &&
                            !view.neighbors &&
                            ( !view.bridge || links.length )
                        "
                        :atlas="atlas"
                        :links="selection?.links || links"
                        :focus-id="view.planet?.id"
                        @visit="emit( 'visit', $event )"
                        @preview="emit( 'preview', $event )"
                    />
                </template>
                <ul v-else-if="isSystem" class="star-planets">
                    <li v-for="{ planet, theory, numerical, total } in systemRows" :key="planet.id">
                        <button
                            :data-visit-planet="planet.id"
                            @click="emit( 'visit', planetPath( planet ) )"
                            @pointerenter="
                                $event.pointerType !== 'touch' && emit( 'preview', 'p-' + planet.id )
                            "
                            @pointerleave="emit( 'preview', '' )"
                            @focus="emit( 'preview', 'p-' + planet.id )"
                            @blur="emit( 'preview', '' )"
                        >
                            <PlanetPortrait :planet="planet" />
                            <span class="planet-number">
                                {{ planet.id }}
                                <small>{{ planet.paper.year }}</small>
                            </span>
                            <span>
                                {{ planet.name }}
                                <small>
                                    {{ countLabel( total, 'result' ) }}
                                    <template v-if="planet.paper.tier === 'core'">· Core</template>
                                    <template v-if="planet.matches">
                                        · {{ planet.matches }} matching
                                    </template>
                                </small>
                                <small>Theory {{ theory }} · Numerical {{ numerical }}</small>
                            </span>
                            <MapIcon name="next" />
                        </button>
                    </li>
                </ul>
                <SurfaceDetails
                    v-else-if="isPlanet"
                    :atlas="atlas"
                    :planet="view.planet"
                    :landed="view.landed"
                    :far-plots="farPlots"
                    :show-arrows="showArrows"
                    @toggle-arrows="emit( 'toggle-arrows' )"
                    :site="view.site"
                    :highlight="view.highlight"
                    :tool="view.tool"
                    @mark="emit( 'mark', $event )"
                    :links="links"
                    @highlight="emit( 'highlight', $event )"
                    @experiment="emit( 'experiment' )"
                    @locations="emit( 'locations' )"
                    @open="open"
                    @visit="emit( 'visit', $event )"
                    @preview="emit( 'preview', $event )"
                />
                <section
                    v-if="locatable && view.level === 'surface' && !listing"
                    class="other-maps"
                >
                    <h4>Locate {{ view.planet.id }} on another map</h4>
                    <div>
                        <button
                            v-for="space in [ false, true ]"
                            :key="String( space )"
                            type="button"
                            :data-locate="space ? '3D' : '2D'"
                            @click="locate( $event, space )"
                        >
                            <strong>{{ space ? '3D' : '2D' }}</strong>
                            {{ space ? 'By year' : 'Paper map' }}
                        </button>
                    </div>
                    <p class="subtle">Select Galaxy to return here.</p>
                    <button
                        class="action secondary compare-maps"
                        type="button"
                        @click="emit( 'visit', mapPath( view.planet.id, null, 200 ) )"
                    >
                        <MapIcon name="orbit" />
                        Compare maps
                    </button>
                </section>
            </template>
        </div>
    </section>
</template>

<style scoped>
.galaxy-panel {
    grid-area: sidebar;
    container: galaxy-rail / inline-size;
    display: flex;
    flex-direction: column;
    min-height: 0;
    min-width: 0;
    color: var(--star-ink);
    background: linear-gradient(145deg, #0a192bec, #06101ef5 55%);
    border-left: 1px solid var(--star-edge);
    font-size: 14px;
    line-height: 1.5;
    overflow-wrap: anywhere;
    --inset: clamp(14px, 1.55vw, 24px);
}
.rail-header {
    display: flex;
    align-items: center;
    padding: 8px 10px 6px var(--inset);
    gap: 4px;
}
.rail-header .section-tag {
    margin-right: auto;
}
.rail-header .expand-map {
    color: var(--star-accent);
}
.switch-branch,
.path-source-link {
    display: inline-flex;
    align-items: center;
    justify-content: center;
    gap: 6px;
    color: var(--star-accent);
    font-size: 13px;
    font-weight: 600;
    text-decoration: none;
    white-space: nowrap;
    min-height: 34px;
    min-width: 34px;
    padding: 3px 9px;
    border: 1px solid var(--star-edge);
    background: #122e43;
    border-radius: 5px;
}
.switch-branch {
    margin-right: auto;
    font-variant-numeric: tabular-nums;
}
.switch-branch:hover,
.path-source-link:hover {
    background: #204964;
}
@container galaxy-rail (width < 343px) {
    .switch-branch,
    .path-source-link {
        padding-inline: 5px;
    }
    .switch-branch {
        gap: 2px;
    }
    .path-source-link svg {
        display: none;
    }
}
@container galaxy-rail (width < 292px) {
    .path-source-link span {
        display: none;
    }
    .path-source-link svg {
        display: block;
    }
}
@container galaxy-rail (width < 260px) {
    .rail-header {
        padding-inline: 8px 5px;
    }
    .rail-header .section-tag {
        font-size: 10px;
        letter-spacing: 0.05em;
    }
    .mode-tabs button {
        padding-inline: 2px;
        font-size: 13px;
    }
    .rail-body :deep(.rail-filters) {
        grid-template-columns: 1fr;
    }
    .rail-body :deep(.neighbor-filters) {
        grid-template-columns: 1fr 1fr;
    }
}
.rail-header .section-tag:focus {
    outline: none;
}
.rail-body {
    flex: 1;
    min-height: 0;
    overflow-y: auto;
    overscroll-behavior: contain;
    padding: 2px var(--inset) 24px;
    scrollbar-color: #38566e transparent;
}
.rail-body:focus-visible {
    outline-offset: -2px;
}
.galaxy-panel :deep(h2) {
    margin: 4px 0 9px;
    font:
        550 clamp(21px, 1.75vw, 27px) / 1.18 system-ui,
        sans-serif;
    letter-spacing: -0.03em;
    text-wrap: balance;
}
.galaxy-panel :deep(h4) {
    font-size: 14px;
    margin: 0 0 7px;
}
.galaxy-panel :deep(p) {
    margin: 7px 0 12px;
}
.galaxy-panel :deep(summary) {
    color: var(--star-accent);
    font-weight: 500;
}
.paper-id {
    font: 12px var(--star-mono);
    color: var(--star-accent);
    letter-spacing: 0.05em;
}
.paper-name {
    color: #e2ebf4;
}
.paper-action {
    padding: 0;
    background: transparent;
    border: none;
    color: var(--star-accent);
    text-decoration: none;
    display: inline-flex;
    gap: 7px;
    align-items: center;
    min-height: 36px;
    font-weight: 600;
    font-size: 13px;
}
.paper-action:hover {
    text-decoration: underline;
}
.other-maps {
    margin-top: 18px;
    border-top: 1px solid var(--star-edge);
    padding-top: 14px;
}
.other-maps > div {
    display: grid;
    grid-template-columns: repeat(2, minmax(0, 1fr));
    gap: 8px;
}
.other-maps button {
    background: transparent;
    border: 1px solid var(--star-edge);
    color: var(--star-ink);
    font-size: 13px;
    min-height: 40px;
    padding: 6px;
}
.other-maps strong {
    font: 600 14px var(--star-mono);
    color: var(--star-accent);
    margin-right: 4px;
}
.other-maps .compare-maps {
    width: 100%;
    margin-top: 10px;
}
.system-actions {
    justify-content: space-between;
}
.planet-actions {
    display: flex;
    flex-wrap: wrap;
    column-gap: 14px;
}
@container galaxy-rail (width < 314px) {
    .planet-actions {
        column-gap: 10px;
    }
    .cross-sections .map-icon {
        display: none;
    }
}
@container galaxy-rail (width < 282px) {
    .planet-actions.mixed .map-icon,
    .planet-actions .compare-paper .map-icon {
        display: none;
    }
}
@container galaxy-rail (width < 234px) {
    .planet-actions {
        column-gap: 8px;
    }
    .planet-actions .paper-action {
        font-size: 12px;
    }
    .planet-actions .map-icon {
        display: none;
    }
}
.rail-body :deep(.mode-tabs) {
    display: grid;
    grid-template-columns: 1fr 1fr;
    gap: 4px;
    margin: 12px 0;
    border-bottom: 1px solid var(--star-edge);
}
.rail-body :deep(.mode-tabs button) {
    border: none;
    border-bottom: 2px solid transparent;
    border-radius: 0;
    color: var(--star-muted);
    min-height: 40px;
    background: transparent;
    font-weight: 600;
}
.rail-body :deep(.mode-tabs button span) {
    font: 13px var(--star-mono);
    margin-left: 4px;
}
.rail-body :deep(.mode-tabs button[aria-pressed='true']) {
    background: linear-gradient(0deg, #6bcdf51a, transparent);
    border-color: var(--star-accent);
    color: var(--star-accent);
}
.star-planets {
    list-style: none;
    padding: 0;
    margin: 0;
}
.star-planets li {
    border-bottom: 1px solid var(--star-edge);
}
.star-planets button {
    width: 100%;
    display: grid;
    grid-template-columns: 44px 3em minmax(0, 1fr) 18px;
    align-items: center;
    gap: 8px;
    text-align: left;
    border: none;
    padding: 7px 4px;
    background: none;
    font-size: 14px;
}
.star-planets .planet-number {
    font: 600 13px/1.5 var(--star-mono);
    color: var(--star-accent);
}
.star-planets small {
    display: block;
    font-size: 12px;
    color: var(--star-muted);
    font-weight: 400;
}
.star-planets .map-icon {
    color: var(--star-muted);
}
.cross-list {
    margin-block: 12px;
}
.cross-list button {
    width: 100%;
    display: flex;
    align-items: center;
    text-align: left;
    padding: 10px 4px;
    border: none;
    border-bottom: 1px solid var(--star-edge);
    color: var(--star-muted);
    background: transparent;
    line-height: 1.46;
    font-size: 13px;
}
.cross-list small {
    margin-inline: auto 6px;
    padding-left: 8px;
    font: 13px var(--star-mono);
}
.rail-header button.expand {
    display: none;
}
@media (max-width: 760px) and (orientation: portrait), (max-width: 479px) {
    .galaxy-panel {
        border-left: none;
        border-top: 1px solid var(--star-edge);
    }
    .rail-header {
        padding-block: 3px;
    }
    .rail-header button.expand {
        display: inline-grid;
    }
    .mode-tabs {
        margin-top: 6px;
    }
    .paper-name {
        display: none;
    }
    .with-result .mode-tabs,
    .with-result .paper-id,
    .with-result .paper-action {
        display: none;
    }
    .with-result .rail-header .sr-only {
        position: static;
        width: auto;
        height: auto;
        overflow: visible;
        clip-path: none;
        white-space: normal;
    }
    .with-result h2 {
        position: absolute;
        width: 1px;
        height: 1px;
        overflow: hidden;
        clip-path: inset(50%);
    }
    .with-result :deep(.site-facts) {
        margin-top: 0;
    }
}
@media (max-width: 479px) and (max-height: 420px) {
    .rail-header {
        padding-block: 0;
    }
    .rail-header button {
        min-height: 30px;
    }
    .paper-galaxy:not(.expanded) .paper-id {
        display: none;
    }
}
@media (max-width: 479px) and (max-height: 363px) {
    .paper-galaxy:not(.expanded) .galaxy-panel {
        display: grid;
        grid-template-columns: minmax(0, 1fr) auto;
        grid-template-rows: minmax(0, 1fr);
        --inset: 8px;
    }
    .paper-galaxy:not(.expanded) .rail-header {
        grid-area: 1 / 2;
        padding-inline: 0 3px;
        gap: 2px;
    }
    .paper-galaxy:not(.expanded) .rail-header :is(.section-tag, .switch-branch) {
        position: absolute;
        clip-path: inset(50%);
        width: 1px;
        height: 1px;
        overflow: hidden;
    }
    .paper-galaxy:not(.expanded) .rail-header button {
        width: 30px;
    }
    .paper-galaxy:not(.expanded) .rail-header .path-source-link span {
        display: none;
    }
    .paper-galaxy:not(.expanded) .rail-header .path-source-link svg {
        display: block;
    }
    .paper-galaxy:not(.expanded) .rail-body {
        grid-area: 1 / 1;
        padding-block: 5px;
    }
    .paper-galaxy:not(.expanded) .rail-body :deep(h2) {
        font-size: 17px;
    }
}
</style>
