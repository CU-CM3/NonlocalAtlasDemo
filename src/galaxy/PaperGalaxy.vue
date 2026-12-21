<script setup>
import {
    computed,
    inject,
    nextTick,
    onBeforeUnmount,
    onMounted,
    ref,
    shallowRef,
    watch,
} from 'vue';
import { packetKey } from '../packet-selection.js';
import { relationTypes } from '../paper-relations.js';
import {
    buildingHighlights,
    comparisonEvidence,
    countLabel,
    galaxyAtlas,
    nearbyLinks,
    neighborhood,
    resultChecks,
    routesFor,
    sourceKinds,
    types,
} from './atlas.js';
import { galaxyHome, isGalaxy, isPathReader } from '../router/index.js';
import { readSearchLocation } from '../search-location.js';
import TheoremMatrixLink from '../components/TheoremMatrixLink.vue';
import { savedCamera } from './camera.js';
import { savedView } from './saved.js';
import { compactSystemName } from './annotations.js';
import { examplePath, reachablePapers } from './paths.js';
import { resultOrbitView } from './resultPaths.js';
import { measureTool } from './measureTool.js';
import { pinnedLinks } from './pinnedLinks.js';
import {
    bridgePath,
    checkPath,
    citationPath,
    comparePath,
    destination,
    distancePath,
    flightMapPath,
    flyPath,
    linkedPath,
    mapPath,
    mentionPath,
    neighborPath,
    pinPath,
    planPath,
    planetPath,
    resultOrbitHref,
    resultPathHref,
    routePath,
    savedPath,
    stopPath,
    systemPath,
    topicPath,
    tracePath,
    yearPath,
} from './location.js';
import ReadingStops from './ReadingStops.vue';
import ResultOrbitSteps from './ResultOrbitSteps.vue';
import RouteFlight from './RouteFlight.vue';
import CompareMaps from './CompareMaps.vue';
import ComparePlanets from './ComparePlanets.vue';
import CompareSources from './CompareSources.vue';
import InteriorExperiment from './InteriorExperiment.vue';
import BuildingLocations from './BuildingLocations.vue';
import PlanetKey from './PlanetKey.vue';
import { hasInteriorExperiment } from './interior.js';
import { publicationScene, publicationSlice } from './timeline.js';
import YearStrip from './YearStrip.vue';
import GalaxyScene from './GalaxyScene.vue';
import GalaxyPanel from './GalaxyPanel.vue';
import { GalaxyGuide } from './guidePanel.js';
import GalaxyDirectory from './GalaxyDirectory.vue';
import PathPicker from './PathPicker.vue';
import MapIcon from './MapIcon.vue';
import LinkFilters from './LinkFilters.vue';
import './galaxy.css';
import './packet.css';

const props = defineProps( {
    hash: String,
    data: Object,
    papers: Array,
    mapPapers: Map,
    connections: Array,
    enabled: Set,
    matches: Array,
    previous3d: Boolean,
    subgraph: Boolean,
} );
const emit = defineEmits( [ 'visit', 'open', 'exit', 'toggle-type', 'full-map', 'title' ] );
const root = ref( null );
const packet = inject( packetKey, null );
const sky = ref( null );
const dialog = ref( null );
const dialogMode = ref( '' );
const locationChart = computed( () => [ 'locations', 'matrix' ].includes( dialogMode.value ) );
const scene = ref( null );
// The comparison replaces the main canvas. Keep the reader's map cameras
// while the two independent comparison cameras are in use.
const cameras = new Map();
const panel = ref( null );
const controls = ref( null );
const player = ref( null );
const scrubYear = ref( null );
const preview = ref( '' );
const peer = ref( '' );
const farPlots = ref( new Set() );
const readout = ref( '' );
const linksOpen = ref( !!history.state?.galaxyLinks );
const picking = ref( false );
const beforeFit = shallowRef( savedCamera( history.state?.galaxyPanel?.beforeFit ) );
const drawn = ref( null );
const expanded = ref( !!history.state?.galaxyPanel?.expanded );
const mapOnly = ref( false );
const showRoutes = ref( true );
const showArrows = ref( true );
const showIds = ref( false );
const labelSpace = ref( 0 );
const zoom = ref( 100 );
const quality = ref( 'loading' );
const atlas = computed( () =>
    galaxyAtlas( props.data, props.papers, props.connections, props.matches ),
);
const visibleMatches = computed( () => atlas.value.sites.filter( ( site ) => site.match ).length );
const location = computed( () => {
    const target = destination( atlas.value, props.hash );
    return target.year && scrubYear.value ? { ...target, year: scrubYear.value } : target;
} );
watch(
    () => props.hash,
    () => {
        scrubYear.value = null;
        const prior = history.state?.galaxyPanel?.camera;
        if ( prior && !cameras.has( prior.key ) ) {
            const restored = savedCamera( prior.pose );
            if ( restored ) cameras.set( prior.key, restored );
        }
    },
    { flush: 'sync', immediate: true },
);
const enabled = computed( () => {
    if ( location.value.voyage ) return location.value.voyage.filters;
    if (
        [ 'compare', 'saved', 'result-path', 'maps' ].includes( location.value.level ) ||
        location.value.citations ||
        location.value.linked
    )
        return new Set( types );
    if ( location.value.itinerary ) return location.value.itinerary.filters;
    if ( location.value.filters ) return location.value.filters;
    const active = new Set( props.enabled );
    // A direct link must still display its own lane after a filter change.
    if ( location.value.link ) active.add( location.value.link.type );
    return active;
} );
const timeline = computed( () =>
    location.value.year ? publicationSlice( atlas.value, location.value ) : null,
);
const routes = computed( () => {
    const scoped =
        timeline.value?.links || location.value.topic?.links || location.value.bridge?.visible;
    const map = scoped ? { ...atlas.value, links: scoped } : atlas.value;
    return routesFor( map, enabled.value );
} );
const highlight = ref( {} );
// Keep the first point in this view only. The second point opens a
// permanent address. Cancel never moves the camera or changes history.
const marking = shallowRef( null );
watch( location, () => ( marking.value = null ) );
watch(
    location,
    ( current, previous ) => {
        if ( current.level !== 'surface' || current.mention || current.measure ) return;
        if ( previous?.site && !current.site && previous.planet === current.planet )
            expanded.value = false;
        // Returning to a paper restores its own controls. A visit from the
        // checks chart carries the exact status, section and search scope.
        const saved = history.state?.galaxyPanel?.highlight;
        if ( saved ) highlight.value = saved;
        else if (
            previous?.level !== 'surface' ||
            previous.mention ||
            previous.measure ||
            previous.planet !== current.planet
        ) {
            const origin = history.state?.galaxyReturn?.href;
            const checks = origin && isGalaxy( origin ) && destination( atlas.value, origin ).checks;
            highlight.value = checks ? { ...checks, matchesOnly: !!props.matches } : {};
        }
        if (
            current.site &&
            !buildingHighlights( current.planet, highlight.value ).results.includes( current.site )
        )
            highlight.value = {};
    },
    { immediate: true },
);
const view = computed( () => {
    const current = location.value;
    if ( current.level === 'saved' )
        return savedView( atlas.value, routes.value, current, packet?.saved.value || [] );
    if ( current.level === 'surface' && !current.mention && !current.measure ) {
        const selected = buildingHighlights( current.planet, highlight.value );
        return {
            ...current,
            highlight: selected,
            tool: measureTool( current, selected, marking.value ),
        };
    }
    if ( timeline.value ) return { ...current, timeline: timeline.value };
    if ( current.checks ) {
        const checks = resultChecks( atlas.value, current.checks, current.system, !!props.matches );
        return { ...current, checks };
    }
    if ( current.level === 'neighbors' ) {
        const routesHere = current.plan || routes.value;
        return { ...current, neighbors: neighborhood( atlas.value, routesHere, current ) };
    }
    return current;
} );
const walking = computed( () => view.value.resultStop !== undefined );
const sceneView = computed( () =>
    walking.value
        ? resultOrbitView( view.value.resultPath, view.value.resultStop )
        : publicationScene( view.value ),
);
const links = computed( () => nearbyLinks( routes.value, view.value ) );
const comparing = computed( () => view.value.level === 'compare' );
const maps = computed( () => view.value.maps );
const voyage = computed( () => view.value.voyage );
const flightPath = computed( () => {
    const route = voyage.value;
    if ( route ) return flightMapPath( route );
} );
const flightReturn = computed( () => {
    if ( view.value.level !== 'surface' && view.value.level !== 'link' ) return;
    const href = history.state?.galaxyReturn?.href;
    if ( href?.split( '/' )[ 1 ] === 'fly' ) return href;
} );
function startFlight() {
    if ( view.value.pinned ) {
        const [ from, to ] = view.value.pinned;
        if ( !to || !reachablePapers( routes.value.links, from ).has( to ) ) return modal( 'path' );
        return visit( flyPath( { from, to, filters: enabled.value } ) );
    }
    const route = examplePath( routes.value.links, atlas.value.planets );
    if ( route ) visit( flyPath( { ...route, filters: enabled.value } ) );
}
const showChecks = computed(
    () =>
        !!view.value.collection?.origin ||
        ( view.value.level === 'surface' && view.value.planet.checks.total > 0 ),
);
const records = computed( () =>
    comparing.value ? comparisonEvidence( links.value, view.value.ends ) : [],
);
const itinerary = computed( () => view.value.itinerary );
const linkSystems = computed( () =>
    [ ...new Set( view.value.ends.map( ( end ) => end.planet.system ) ) ].join( ' · ' ),
);
// Make the browser's history and bookmarks identify the selected result or route.
const place = computed( () => {
    if ( view.value.pinned ) return 'Pinned links · ' + view.value.pinned.join( ' and ' );
    if ( maps.value ) {
        const { from, to } = maps.value;
        return 'Compare maps · ' + from + ( to ? ' and ' + to : '' );
    }
    if ( voyage.value ) {
        const { trace, step } = voyage.value;
        return (
            'Flight · ' +
            trace.ids[ step ] +
            ' to ' +
            trace.ids[ step + 1 ] +
            ' · Step ' +
            ( step + 1 ) +
            ' of ' +
            trace.legs.length
        );
    }
    const { checks, system, second, planet, site, trace, from, to, link } = view.value;
    if ( view.value.topic ) return 'Shared topics · ' + view.value.topic.label;
    if ( view.value.resultPath ) {
        const { start, end } = view.value.resultPath;
        if ( walking.value ) {
            const { nodes } = view.value.resultPath;
            const i = view.value.resultStop;
            return 'Result path · ' + nodes[ i ].key + ' · Stop ' + ( i + 1 ) + ' of ' + nodes.length;
        }
        return 'Result path · ' + start.key + ' to ' + end.key;
    }
    if ( view.value.measure ) {
        const { from, to, pair } = view.value.measure;
        return (
            planet.id +
            ' · ' +
            from.code +
            ' and ' +
            to.code +
            ' · ' +
            pair.angle.toFixed( 1 ) +
            '°' +
            ( view.value.landed ? ' · Ground view' : '' )
        );
    }
    if ( view.value.mention ) {
        const { from, to } = view.value.mention;
        return (
            planet.id +
            ' · ' +
            from.code +
            ' mentions ' +
            to.code +
            ( view.value.landed ? ' · Ground view' : '' )
        );
    }
    if ( view.value.collection ) {
        const { origin, target } = view.value.collection;
        return [ 'Saved results', origin?.key, target?.key ].filter( Boolean ).join( ' · ' );
    }
    if ( timeline.value )
        return [
            'Timeline',
            timeline.value.year,
            view.value.subset?.label,
            system?.name,
            second?.name,
        ]
            .filter( Boolean )
            .join( ' · ' );
    if ( checks )
        return [ 'Result checks', sourceKinds[ checks.basis ], system?.name ]
            .filter( Boolean )
            .join( ' · ' );
    if ( view.value.linked ) {
        const { origin, target } = view.value.linked;
        return 'Results in links · ' + origin.key + ' and ' + target.key;
    }
    if ( comparing.value )
        return (
            'Compare ' +
            view.value.ends
                .map( ( end ) => [ end.planet.id, end.current?.code ].filter( Boolean ).join( ' ' ) )
                .join( ' and ' )
        );
    if ( trace ) return 'Path from ' + from + ' to ' + to;
    if ( view.value.citations ) {
        const { mode, current } = view.value.citations;
        if ( !current ) return 'Shared citations · ' + from + ' and ' + to;
        return mode === 'references'
            ? from + ' and ' + to + ' cite ' + current.planet.id
            : current.planet.id + ' cites ' + from + ' and ' + to;
    }
    if ( link ) return relationTypes[ link.type ].label + ' · ' + link.from + ' · ' + link.to;
    if ( view.value.plan ) return 'Flight plan · ' + view.value.plan.trace.ids.join( ' to ' );
    if ( view.value.neighbors ) return 'Links · ' + planet.id + ' · ' + planet.name;
    const altitude = view.value.landed ? 'Ground view' : '';
    if ( itinerary.value )
        return [
            planet.id,
            site?.code,
            altitude,
            'Stop ' + ( itinerary.value.step + 1 ) + ' of ' + itinerary.value.trace.ids.length,
            planet.name,
        ]
            .filter( Boolean )
            .join( ' · ' );
    if ( planet ) return [ planet.id, site?.code, altitude, planet.name ].filter( Boolean ).join( ' · ' );
    if ( second ) return system.name + ' · ' + second.name;
    return system?.name;
} );
watch( place, ( name ) => emit( 'title', name ? name + ' · Galaxy' : 'Galaxy' ), { immediate: true } );
const overview = computed(
    () =>
        view.value.level === 'galaxy' &&
        !view.value.collection &&
        !view.value.second &&
        !view.value.checks &&
        !timeline.value,
);
const showingLinks = computed(
    () => !!view.value.neighbors || !!view.value.pinned || linksOpen.value,
);
const openPanel = computed(
    () =>
        !voyage.value && !maps.value && !comparing.value && ( !overview.value || showingLinks.value ),
);
const crowded = computed(
    () => openPanel.value && !mapOnly.value && labelSpace.value < props.papers.length,
);
const idsVisible = computed( () => overview.value && showIds.value && !crowded.value );
const selection = computed( () =>
    overview.value && ( view.value.pinned || picking.value )
        ? pinnedLinks( atlas.value, routes.value, view.value.pinned || [] )
        : undefined,
);
function zoomBack() {
    if ( !beforeFit.value ) return;
    if ( overview.value ) scene.value?.fitPair( beforeFit.value );
    beforeFit.value = null;
}
async function fitPair() {
    if ( expanded.value ) {
        expanded.value = false;
        await nextTick();
    }
    if ( !selection.value?.other ) return;
    if ( beforeFit.value ) return zoomBack();
    const camera = scene.value.readCamera();
    if ( scene.value.fitPair() ) beforeFit.value = camera;
}
function pinPapers( ids ) {
    if ( !overview.value ) return;
    // Reversing the two selectors keeps the same shot. A different pair
    // may be outside the frame, so return to the original camera first.
    if ( !ids || ids.length !== 2 || !ids.every( ( id ) => selection.value?.ids.includes( id ) ) )
        zoomBack();
    preview.value = '';
    picking.value = !!ids && !ids.length;
    linksOpen.value = true;
    // Only the choice of papers and filters belongs in a shared address.
    // Picking the first planet is a temporary mode on the current map.
    const href = ids?.length ? pinPath( ids, enabled.value ) : galaxyHome;
    emit( 'visit', href, { links: true } );
    if ( picking.value ) {
        // Picking on a small map needs room for all the ID buttons.
        expanded.value = false;
        if ( crowded.value ) expandMap();
        else nextTick( () => scene.value?.focus() );
    } else if ( mapOnly.value ) restorePanel();
}
// Filters, alternative paths and source choices belong to the same panel.
// Preserve its scroll position and the keyboard focus on the active control.
const panelKey = computed( () => {
    if ( view.value.pinned ) return galaxyHome;
    if ( maps.value ) return mapPath();
    if ( voyage.value ) return flyPath( voyage.value );
    const { link, checks, trace, system, second, from, to } = view.value;
    if ( view.value.collection ) return savedPath();
    if ( view.value.resultPath ) return resultPathHref();
    if ( view.value.topic ) return topicPath();
    if ( view.value.measure ) return distancePath( view.value.planet );
    if ( view.value.mention ) return mentionPath();
    if ( timeline.value ) return yearPath( timeline.value.start, null, system, second );
    if ( comparing.value ) return comparePath( ...[ from, to ].sort() );
    if ( view.value.linked ) return linkedPath();
    if ( view.value.citations ) return citationPath( from, to );
    if ( view.value.plan ) return planPath( view.value.plan.trace.ids, null, view.value.plan.before );
    if ( view.value.neighbors ) return neighborPath( view.value.planet );
    if ( link ) return routePath( link );
    if ( checks ) return checkPath( 'all', '', system );
    if ( trace ) return tracePath( from, to );
    if ( second ) return bridgePath( system, second );
    // Changing altitude keeps the same paper and scroll position.
    if ( view.value.landed ) {
        const { planet, site, itinerary } = view.value;
        return itinerary ? stopPath( itinerary, planet, site, false ) : planetPath( planet, site );
    }
    return props.hash;
} );
const dialogTitle = computed(
    () =>
        ( {
            directory: 'Search this galaxy',
            guide: 'Galaxy guide',
            path: 'Find a path',
            compare: 'Compare papers',
            experiment: 'Interior experiment',
            matrix: view.value.planet?.id + ' · Theory and experiments',
            locations:
                view.value.planet?.id +
                ( view.value.landed ? ' · Globe positions' : ' · Building locations' ),
            signals: view.value.collection
                ? 'Checks for saved results'
                : view.value.planet?.id + ' · Result checks',
            sources: 'Connections · ' + view.value.from + ' and ' + view.value.to,
            common: 'Connections · ' + view.value.from + ' and ' + view.value.to,
        } )[ dialogMode.value ],
);

function open( href, trigger ) {
    // A reader can open another galaxy view before returning here.
    // Capture the active control even after a tap on a touchscreen.
    trigger?.focus( { preventScroll: true } );
    const position = readingPosition( '' );
    if ( trigger?.matches( '.theorem-matrix' ) )
        position.panel = { ...position.panel, matrixLink: true };
    emit( 'open', href, trigger, position );
}
async function modal( mode ) {
    player.value?.pause();
    if ( voyage.value || maps.value ) scene.value?.pause();
    // Escape can close the native dialog one frame before its close
    // event. A quick reopen must start at the current result.
    if ( dialogMode.value && !dialog.value?.open ) {
        dialogMode.value = '';
        await nextTick();
    }
    dialogMode.value = mode;
    await nextTick();
    if ( dialogMode.value === mode && dialog.value && !dialog.value.open ) dialog.value.showModal();
}
function closed() {
    // A close event can arrive one frame after a different dialog opens.
    if ( !dialog.value?.open ) dialogMode.value = '';
}
function seek( year ) {
    const { system, second, subset } = view.value;
    const href = yearPath( year, enabled.value, system, second, subset );
    // A held arrow key can change the slider faster than the browser can
    // store addresses. Keep the slider and the map at the latest input.
    scrubYear.value = href === props.hash ? null : year;
    if ( href === props.hash ) emit( 'visit', href );
    else visit( href );
}
function pauseOutside( event ) {
    if ( player.value && !event.target.closest( '.year-strip' ) ) player.value.pause();
    if ( voyage.value && !event.target.closest( '.route-flight' ) ) scene.value?.pause?.();
    if ( maps.value && !event.target.closest( '.map-comparison' ) ) scene.value?.pause?.();
}
function visit( href, fromScene = false, initialHighlight ) {
    if (
        voyage.value?.custom &&
        href === flightPath.value &&
        history.state?.galaxyReturn?.href === href
    )
        return resume( href );
    // Opening a stop, its surface or one of its buildings retains the exact
    // path. A new search is independent of the path the reader came from.
    const route = itinerary.value || ( view.value.trace?.count ? view.value : null );
    if (
        route &&
        ( !dialog.value?.open || locationChart.value || dialogMode.value === 'signals' ) &&
        [ 'paper', 'land' ].includes( href.split( '/' )[ 1 ] )
    ) {
        const target = destination( atlas.value, href );
        if ( target.planet && route.trace.ids.includes( target.planet.id ) )
            href = stopPath( route, target.planet, target.site, !!target.landed );
    }
    if ( dialog.value?.open ) dialog.value.close();
    if ( href === galaxyHome && view.value.pinned ) return toggleLinks( false );
    if ( href === props.hash ) {
        // A second choice can cancel an earlier, still pending, visit.
        if ( initialHighlight ) highlight.value = initialHighlight;
        emit( 'visit', href );
        if ( mapOnly.value ) restorePanel();
        linksOpen.value = false;
        picking.value = false;
        // Highlighting a type on this globe must leave the camera in place.
        if ( !initialHighlight || dialogMode.value !== 'signals' ) scene.value?.revisit();
        return;
    }
    emit( 'visit', href, { ...readingPosition( href, fromScene ), fromScene, initialHighlight } );
}
function readingPosition( href, fromScene ) {
    // A result change within a comparison keeps both worlds mounted.
    // Save their two views only when the reader leaves the comparison.
    let position = panel.value?.remember();
    if ( voyage.value || maps.value ) position = scene.value?.remember?.();
    if ( comparing.value && !href.startsWith( galaxyHome + '/compare/' ) )
        position = scene.value?.remember();
    const camera = scene.value?.bookmark?.();
    if ( camera ) position = { ...position, camera };
    if (
        fromScene &&
        selection.value?.origin &&
        document.activeElement?.matches( '.galaxy-stage button[data-map-key]' )
    )
        position = { ...position, mapKey: document.activeElement.dataset.mapKey };
    if ( beforeFit.value ) position = { ...position, beforeFit: beforeFit.value };
    if ( expanded.value ) position = { ...position, expanded: true };
    const flight = voyage.value && flyPath( voyage.value, voyage.value.step );
    return { links: linksOpen.value, panel: position, flight };
}
function locate( space ) {
    const id = maps.value?.from || view.value.planet.id;
    if ( props.mapPapers?.has( id ) )
        emit( 'exit', space, { ...readingPosition( '' ), locate: { id, space } } );
}
function toggleType( type ) {
    if ( view.value.plan?.locked.has( type ) ) return;
    if ( !view.value.filters ) return emit( 'toggle-type', type );
    // Relationship views keep their own filters in the URL.
    const filters = new Set( enabled.value );
    if ( filters.has( type ) ) filters.delete( type );
    else filters.add( type );
    const { system, second, from, to, planet, direction, area } = view.value;
    if ( view.value.pinned ) return visit( pinPath( view.value.pinned, filters ) );
    if ( view.value.topic ) return visit( topicPath( view.value.topic, filters ) );
    if ( timeline.value )
        return visit( yearPath( timeline.value.year, filters, system, second, view.value.subset ) );
    if ( view.value.plan )
        return visit( planPath( view.value.plan.trace.ids, filters, view.value.plan.before ) );
    if ( view.value.neighbors ) return visit( neighborPath( planet, filters, direction, area ) );
    if ( second ) return visit( bridgePath( system, second, filters, view.value.bridge.direction ) );
    visit( tracePath( from, to, filters ) );
}
const returnPage = computed( () => {
    const href = props.hash && history.state?.galaxyReturn?.href;
    if ( !href ) return;
    if ( isPathReader( href ) ) return { label: 'Paths', title: 'Back to result path' };
    if ( readSearchLocation( href )?.matrix )
        return { label: 'Matrix', title: 'Back to result matrix' };
} );
function resume( fallback ) {
    const back = history.state?.galaxyReturn;
    if ( back?.href && ( isGalaxy( back.href ) || returnPage.value ) ) {
        const available = window.navigation?.currentEntry?.index ?? history.length - 1;
        if ( back.depth > 0 && back.depth <= available ) history.go( -back.depth );
        else if ( returnPage.value ) open( back.href );
        else emit( 'visit', back.href, { recover: true } );
    } else visit( fallback );
}
function returnToPath() {
    const { from, to, filters, option } = itinerary.value;
    resume( tracePath( from, to, filters, option ) );
}
function up() {
    if ( voyage.value ) return resume( flightPath.value );
    if ( mapOnly.value ) return restorePanel();
    if ( view.value.plan || maps.value ) return resume( galaxyHome );
    if ( view.value.collection || view.value.topic || view.value.resultPath )
        return resume( galaxyHome );
    const { system, second, planet, site, link, trace, checks } = view.value;
    if ( timeline.value )
        return system
            ? visit( yearPath( timeline.value.year, enabled.value, null, null, view.value.subset ) )
            : resume( galaxyHome );
    if ( checks )
        return visit(
            system ? checkPath( checks.section, checks.status, null, checks.basis ) : galaxyHome,
        );
    if ( view.value.linked ) return resume( checkPath() );
    if ( view.value.mention || view.value.measure )
        return resume( planetPath( planet, null, view.value.landed ) );
    if ( view.value.citations ) return resume( comparePath( view.value.from, view.value.to ) );
    if ( link || trace || second || view.value.neighbors || comparing.value )
        return resume( planet ? planetPath( planet ) : galaxyHome );
    if ( planet && !itinerary.value && history.state?.galaxyReturn?.direct )
        return resume( planetPath( planet ) );
    if ( site ) return visit( planetPath( planet, null, view.value.landed ) );
    if ( view.value.landed ) return visit( planetPath( planet ) );
    if ( itinerary.value ) return returnToPath();
    if ( planet ) return resume( systemPath( system ) );
    if ( system ) return resume( galaxyHome );
    if ( view.value.unavailable ) return visit( galaxyHome );
    if ( showingLinks.value ) return toggleLinks( false );
    emit( 'exit', props.previous3d );
}
function shortcut( event ) {
    if (
        event.defaultPrevented ||
        event.ctrlKey ||
        event.metaKey ||
        event.altKey ||
        event.isComposing
    )
        return;
    if ( root.value.closest( '[hidden]' ) || document.querySelector( 'dialog[open]' ) ) return;
    if ( event.key === 'p' && overview.value && !event.repeat ) {
        if ( event.target.closest( 'input, select, textarea, [contenteditable], .galaxy-panel' ) )
            return;
        const id = scene.value?.previewPaper?.();
        if ( id ) {
            event.preventDefault();
            pinPapers( [ id ] );
        }
    } else if ( event.key === '/' || event.key === '?' ) {
        event.preventDefault();
        modal( event.key === '/' ? 'directory' : 'guide' );
    } else if ( event.key === 'Escape' && !event.repeat ) {
        event.preventDefault();
        if ( marking.value ) {
            marking.value = null;
            return;
        }
        if ( player.value?.pause() ) return;
        if ( scene.value?.dismiss?.() ) return;
        if ( selection.value && !expanded.value && !mapOnly.value ) {
            pinPapers( selection.value.other ? [ selection.value.origin.id ] : null );
            return;
        }
        if ( expanded.value ) expanded.value = false;
        else up();
    }
}
function toggleLinks( show ) {
    if ( mapOnly.value ) restorePanel();
    const { planet, neighbors } = view.value;
    if ( planet ) {
        if ( show && !neighbors ) visit( neighborPath( planet, enabled.value ) );
        if ( !show && neighbors ) {
            if ( isSurfaceAddress( history.state?.galaxyReturn?.href || '' ) ) up();
            else visit( planetPath( planet ) );
        }
        return;
    }
    if ( !show ) {
        picking.value = false;
        zoomBack();
        if ( view.value.pinned ) emit( 'visit', galaxyHome, { links: false } );
    }
    linksOpen.value = show;
    preview.value = '';
    if ( overview.value ) nextTick( () => ( show ? panel.value?.focus() : scene.value?.focus() ) );
}
function expandMap() {
    expanded.value = false;
    mapOnly.value = true;
    nextTick( () => scene.value?.focus() );
}
function focusControls() {
    controls.value?.querySelector( 'button' )?.focus( { preventScroll: true } );
}
function toggleIds() {
    showIds.value = !idsVisible.value;
    if ( showIds.value && crowded.value ) expandMap();
}
function restorePanel() {
    mapOnly.value = false;
    nextTick( () => panel.value?.focusMapButton() );
}
function switchAltitude() {
    const { planet, mention, measure, site, landed } = view.value;
    if ( measure ) return visit( distancePath( planet, measure.from, measure.to, !landed ) );
    visit( mention ? mentionPath( planet, mention, !landed ) : planetPath( planet, site, !landed ) );
}
let lastStop;
function switchResultView() {
    const route = view.value.resultPath;
    const { start, end, option } = route;
    if ( walking.value ) {
        lastStop = { from: start.key, to: end.key, index: view.value.resultStop };
        visit( resultPathHref( start.site, end.site, option ) );
    } else {
        // Each shortest path has the same number of steps. Keep the same
        // position when the reader changes branches or reverses the diagram.
        let index = 0;
        if ( lastStop?.from === start.key && lastStop.to === end.key ) index = lastStop.index;
        if ( lastStop?.from === end.key && lastStop.to === start.key )
            index = route.steps.length - lastStop.index;
        visit( resultOrbitHref( route, route.nodes[ index ] ? index : 0 ) );
    }
}
function showPassage() {
    mapOnly.value = false;
    nextTick( () => panel.value?.showPassage() );
}
function isSurfaceAddress( hash ) {
    return [ 'paper', 'land', 'stop', 'mentions', 'distance' ].includes( hash.split( '/' )[ 1 ] );
}
async function restorePosition( position ) {
    const saved = position?.camera;
    if ( saved?.closeup && saved.claimId === view.value.site?.claim.id )
        scene.value?.restoreCamera?.( saved.closeup );
    if ( openPanel.value ) await panel.value?.focus( position );
    if ( position?.matrixLink )
        return root.value?.querySelector( '.theorem-matrix' )?.focus( { preventScroll: true } );
    if ( !openPanel.value || position?.mapKey ) scene.value?.focus( position );
}
watch( [ () => props.hash, panelKey ], ( [ hash, key ], [ previous, last ] ) => {
    if ( dialog.value?.open ) dialog.value.close();
    dialogMode.value = '';
    preview.value = '';
    peer.value = '';
    // A pasted address can change the two papers without leaving the
    // overview. Only in-app selector changes have an explicit panel state.
    const bookmark =
        overview.value &&
        history.state?.galaxyLinks === undefined &&
        ( view.value.pinned || previous?.startsWith( galaxyHome + '/pin/' ) );
    if ( bookmark ) zoomBack();
    if ( key === last && !bookmark ) {
        // Keep the active filter. A path suggestion, however, disappears
        // once a route exists. Back restores the original suggestion.
        const position = history.state?.galaxyPanel;
        if ( position ) nextTick( () => panel.value?.focus( position ) );
        else if (
            view.value.trace?.count &&
            document.activeElement?.hasAttribute( 'data-path-option' )
        )
            nextTick( () => root.value?.querySelector( '.read-path' )?.focus() );
        return;
    }
    readout.value = '';
    const reading = itinerary.value && document.activeElement?.closest( '.reading-stops button' );
    mapOnly.value = false;
    if ( history.state?.galaxyPanel?.expanded ) expanded.value = true;
    else if ( !isSurfaceAddress( hash ) || !isSurfaceAddress( previous ) ) expanded.value = false;
    linksOpen.value = !!history.state?.galaxyLinks;
    picking.value = false;
    beforeFit.value = savedCamera( history.state?.galaxyPanel?.beforeFit );
    nextTick( () => {
        if ( !root.value || root.value.closest( '[hidden]' ) ) return;
        if ( bookmark && selection.value?.other && props.hash === hash ) fitPair();
        if ( reading?.isConnected ) {
            const button = reading.disabled
                ? root.value.querySelector( '[aria-current="step"]' )
                : reading;
            button?.focus( { preventScroll: true } );
            return;
        }
        restorePosition( history.state?.galaxyPanel );
    } );
} );
function parallax( pose ) {
    if ( !sky.value ) return;
    const x = 1.25 * Math.sin( pose.yaw ) + 0.37 * Math.tanh( pose.x );
    const y = 1.25 * Math.sin( pose.pitch ) + 0.37 * Math.tanh( pose.y );
    const magnification = 1.05 + 0.009 * ( Math.min( pose.zoom, 5 ) - 1 );
    sky.value.style.transform = `translate(${x}%, ${y}%) scale(${magnification})`;
}
onMounted( () => {
    document.addEventListener( 'keydown', shortcut );
    const position = history.state?.galaxyPanel;
    if ( position ) nextTick( () => restorePosition( position ) );
    // A new tab has no previous map position. Frame a shared pair once.
    else if ( selection.value?.other ) fitPair();
} );
onBeforeUnmount( () => document.removeEventListener( 'keydown', shortcut ) );
</script>

<template>
    <div
        ref="root"
        class="paper-galaxy"
        :class="{ 'with-panel': openPanel && !mapOnly, expanded, 'map-only': mapOnly }"
        :data-level="view.level"
        :data-year="view.year"
        @pointerdown.capture="pauseOutside"
        @focusin="pauseOutside"
    >
        <div class="sky-frame" aria-hidden="true">
            <div class="star-sky" ref="sky"></div>
        </div>
        <header class="star-head">
            <button
                type="button"
                class="star-brand"
                aria-label="Nonlocal Atlas galaxy overview"
                @click="visit( galaxyHome )"
            >
                <MapIcon name="galaxy" />
                <span>
                    <span class="brand-full">Nonlocal</span>
                    Atlas
                </span>
            </button>
            <button
                type="button"
                class="star-search"
                aria-label="Search this galaxy"
                title="Search this galaxy (/)"
                aria-haspopup="dialog"
                @click="modal( 'directory' )"
            >
                <MapIcon name="search" />
                <span>Search papers</span>
                <kbd>/</kbd>
            </button>
            <TheoremMatrixLink @open="open" />
            <button
                type="button"
                class="star-path"
                aria-label="Find a path"
                title="Find a path between papers"
                aria-haspopup="dialog"
                :disabled="papers.length < 2"
                @click="modal( 'path' )"
            >
                <MapIcon name="path" />
                <span>Find a path</span>
            </button>
            <button
                type="button"
                class="star-compare"
                aria-label="Compare two papers"
                title="Compare two papers"
                aria-haspopup="dialog"
                :disabled="papers.length < 2"
                @click="modal( 'compare' )"
            >
                <MapIcon name="compare" />
                <span>Compare</span>
            </button>
            <button
                type="button"
                class="icon-button"
                aria-label="Galaxy guide"
                title="Galaxy guide (?)"
                aria-haspopup="dialog"
                @click="modal( 'guide' )"
            >
                <MapIcon name="guide" />
            </button>
            <div class="galaxy-views" role="group" aria-label="Map view">
                <button aria-label="2D view" type="button" @click="emit( 'exit', false )">2D</button>
                <button aria-label="3D view" type="button" @click="emit( 'exit', true )">3D</button>
                <button
                    type="button"
                    aria-label="Galaxy view"
                    aria-pressed="true"
                    @click="visit( galaxyHome )"
                >
                    <MapIcon name="galaxy" />
                    <span>Galaxy</span>
                </button>
            </div>
        </header>

        <div class="star-heading">
            <div v-if="overview" class="map-totals" aria-live="polite">
                <span class="system-count">{{ countLabel( atlas.systems.length, 'system' ) }}</span>
                <span class="paper-count">{{ countLabel( papers.length, 'paper' ) }}</span>
                <button
                    type="button"
                    class="checks-entry"
                    aria-label="Result checks"
                    :aria-description="
                        matches
                            ? visibleMatches + ( visibleMatches === 1 ? ' match' : ' matches' )
                            : countLabel( atlas.sites.length, 'result' )
                    "
                    title="Explore result checks"
                    @click="visit( checkPath() )"
                >
                    <MapIcon name="checks" />
                    <span v-if="matches" class="match-total">
                        {{ visibleMatches }}
                        <span class="count-label">
                            {{ visibleMatches === 1 ? 'match' : 'matches' }}
                        </span>
                    </span>
                    <span v-else>
                        {{ atlas.sites.length }}
                        <span class="count-label">
                            {{ atlas.sites.length === 1 ? 'result' : 'results' }}
                        </span>
                    </span>
                </button>
                <button
                    v-if="atlas.years.length"
                    type="button"
                    class="checks-entry time-entry"
                    aria-label="Publication timeline"
                    title="Explore publication years"
                    @click="visit( yearPath( atlas.years.at( -1 ), enabled ) )"
                >
                    <MapIcon name="timeline" />
                    <span>Timeline</span>
                </button>
                <button
                    v-if="links.length"
                    type="button"
                    class="checks-entry flight-entry"
                    aria-label="Fly a path between papers"
                    title="Fly a path between papers"
                    @click="startFlight"
                >
                    <MapIcon name="flight" />
                    <span>Fly</span>
                </button>
                <button
                    v-if="papers.length"
                    type="button"
                    class="checks-entry maps-entry"
                    aria-label="Compare maps"
                    title="Track the same papers in 2D, 3D and Galaxy"
                    @click="visit( mapPath( view.pinned?.[ 0 ], view.pinned?.[ 1 ] ) )"
                >
                    <MapIcon name="orbit" />
                    <span>Maps</span>
                </button>
                <button
                    v-if="packet?.saved.value.length"
                    type="button"
                    class="checks-entry saved-entry"
                    :aria-label="'Map saved results · ' + packet.saved.value.length + ' in packet'"
                    title="Map the results in your research packet"
                    @click="visit( savedPath() )"
                >
                    <MapIcon name="saved" />
                    <span>Saved</span>
                    {{ packet.saved.value.length }}
                </button>
            </div>
            <nav v-else aria-label="Galaxy navigation" class="galaxy-trail">
                <button
                    type="button"
                    class="icon-button"
                    :aria-label="returnPage?.title || 'Back one level'"
                    :title="returnPage?.title || 'Back one level'"
                    @click="up"
                >
                    <MapIcon name="back" />
                </button>
                <button type="button" @click="visit( galaxyHome )">Galaxy</button>
                <template v-if="voyage">
                    <MapIcon name="next" />
                    <button type="button" @click="visit( flightPath )">
                        {{ voyage.from }} to {{ voyage.to }}
                    </button>
                    <MapIcon name="next" />
                    <span>Flight</span>
                </template>
                <template v-else-if="maps">
                    <MapIcon name="next" />
                    <span>Compare maps</span>
                </template>
                <template v-else-if="view.collection">
                    <MapIcon name="next" />
                    <span>
                        Saved results
                        <template v-if="view.collection.origin">
                            · {{ view.collection.origin.key }}
                        </template>
                    </span>
                </template>
                <template v-else-if="view.resultPath">
                    <MapIcon name="next" />
                    <ResultOrbitSteps
                        v-if="walking"
                        :path="view.resultPath"
                        :stop="view.resultStop"
                        @visit="visit"
                    />
                    <span v-else>
                        {{ view.resultPath.start.key }} to {{ view.resultPath.end.key }}
                    </span>
                </template>
                <template v-else-if="view.topic">
                    <MapIcon name="next" />
                    <span>Shared topics · {{ view.topic.label }}</span>
                </template>
                <template v-else-if="timeline">
                    <MapIcon name="next" />
                    <button v-if="view.system" @click="up">
                        {{ view.subset?.label || 'Timeline' }}
                    </button>
                    <span v-else>{{ view.subset?.label || 'Timeline' }}</span>
                    <template v-if="view.system">
                        <MapIcon name="next" />
                        <span>{{ view.second ? 'Between systems' : view.system.name }}</span>
                    </template>
                </template>
                <template v-else-if="view.checks">
                    <MapIcon name="next" />
                    <button v-if="view.system" @click="up">Result checks</button>
                    <span v-else>
                        Result checks
                        <template v-if="view.checks.basis">
                            · {{ sourceKinds[ view.checks.basis ] }}
                        </template>
                    </span>
                    <template v-if="view.system">
                        <MapIcon name="next" />
                        <span>{{ view.system.name }}</span>
                    </template>
                </template>
                <template v-else-if="itinerary">
                    <MapIcon name="next" />
                    <button type="button" aria-label="Return to path" @click="returnToPath">
                        {{ itinerary.from }} to {{ itinerary.to }}
                    </button>
                    <MapIcon name="next" />
                    <span>
                        Stop {{ itinerary.step + 1 }} of {{ itinerary.trace.ids.length }} ·
                        {{ view.planet.id }}
                    </span>
                </template>
                <template v-else-if="comparing">
                    <MapIcon name="next" />
                    <span>Compare · {{ view.from }} and {{ view.to }}</span>
                </template>
                <template v-else-if="view.citations">
                    <MapIcon name="next" />
                    <span>Citations · {{ view.from }} and {{ view.to }}</span>
                </template>
                <template v-else-if="view.linked">
                    <MapIcon name="next" />
                    <span>Results in links · {{ view.linked.origin.key }}</span>
                </template>
                <template v-else-if="view.mention || view.measure">
                    <MapIcon name="next" />
                    <button
                        type="button"
                        class="pair-jump"
                        @click="visit( planetPath( view.planet, null, view.landed ) )"
                    >
                        {{ view.planet.id }}
                    </button>
                    <MapIcon name="next" />
                    <span v-if="view.measure" class="pair-name">
                        {{ view.measure.from.code }} · {{ view.measure.to.code }}
                        <small>· {{ view.measure.pair.angle.toFixed( 1 ) }}°</small>
                    </span>
                    <span v-else class="pair-name">
                        {{ view.mention.from.code }}
                        <small>mentions</small>
                        <b aria-hidden="true">→</b>
                        {{ view.mention.to.code }}
                    </span>
                </template>
                <template v-else-if="view.trace">
                    <MapIcon name="next" />
                    <span>
                        {{ view.trace.count ? 'Path' : 'No path' }} · {{ view.from }} to
                        {{ view.to }}
                    </span>
                </template>
                <template v-else-if="flightReturn">
                    <MapIcon name="next" />
                    <button
                        type="button"
                        aria-label="Return to flight"
                        @click="resume( flightReturn )"
                    >
                        Flight
                    </button>
                    <MapIcon name="next" />
                    <span v-if="view.planet">{{ view.planet.id }} {{ view.site?.code }}</span>
                    <span v-else>
                        {{ view.link.from }}
                        {{ relationTypes[ view.link.type ].directed ? '→' : '·' }} {{ view.link.to }}
                    </span>
                </template>
                <template v-else-if="view.link">
                    <MapIcon name="next" />
                    <span>
                        {{ view.link.from }}
                        {{ relationTypes[ view.link.type ].directed ? '→' : '·' }} {{ view.link.to }}
                    </span>
                </template>
                <template v-else-if="view.plan">
                    <MapIcon name="next" />
                    <span>
                        Flight plan · {{ view.plan.trace.ids.length }}
                        {{ view.plan.trace.ids.length === 1 ? 'stop' : 'stops' }}
                    </span>
                    <MapIcon name="next" />
                    <button type="button" @click="visit( planetPath( view.planet ) )">
                        {{ view.planet.id }}
                    </button>
                </template>
                <template v-else-if="view.neighbors">
                    <MapIcon name="next" />
                    <button type="button" @click="toggleLinks( false )">{{ view.planet.id }}</button>
                    <MapIcon name="next" />
                    <span>Links</span>
                </template>
                <template v-else-if="view.second">
                    <MapIcon name="next" />
                    <span>Between systems</span>
                </template>
                <template v-else-if="view.system">
                    <MapIcon name="next" />
                    <button
                        type="button"
                        v-if="view.planet"
                        class="system-jump"
                        :aria-label="view.system.name"
                        :title="view.system.name"
                        @click="visit( systemPath( view.system ) )"
                    >
                        <span>{{ view.system.name }}</span>
                        <span class="short-name">{{ compactSystemName( view.system ) }}</span>
                        <MapIcon name="star" />
                    </button>
                    <span v-else>{{ view.system.name }}</span>
                    <template v-if="view.planet">
                        <MapIcon name="next" />
                        <button type="button" @click="visit( planetPath( view.planet ) )">
                            {{ view.planet.id }}
                        </button>
                    </template>
                </template>
            </nav>
            <button
                v-if="view.resultPath"
                type="button"
                class="surface-level"
                data-result-view
                :aria-label="walking ? 'Show path diagram' : 'Follow this path in orbit'"
                :title="walking ? 'Show the whole path' : 'Visit each building on its globe'"
                @click="switchResultView"
            >
                <MapIcon :name="walking ? 'path' : 'orbit'" />
                <span>{{ walking ? 'Diagram' : 'Orbit' }}</span>
            </button>
            <button
                v-if="view.level === 'surface' && view.planet.sites.length"
                type="button"
                class="surface-level"
                :data-land="!!view.landed"
                :aria-label="view.landed ? 'Return to orbit' : 'Land on ' + view.planet.id"
                :title="view.landed ? 'Return to orbit' : 'View the buildings on the ground'"
                @click="switchAltitude"
            >
                <MapIcon :name="view.landed ? 'orbit' : 'land'" />
                <span>{{ view.landed ? 'Orbit' : 'Land' }}</span>
            </button>
            <button
                v-if="view.tool"
                type="button"
                data-globe-ruler
                class="ruler-toggle"
                :aria-pressed="view.tool.active"
                :aria-label="view.tool.active ? 'Cancel measurement' : 'Measure between buildings'"
                :title="view.tool.active ? 'Cancel measurement (Esc)' : view.tool.instruction"
                @click="marking = view.tool.active ? null : {}"
            >
                <MapIcon :name="view.tool.active ? 'close' : 'measure'" />
                <span v-if="!view.tool.active">Measure</span>
                <b v-else>{{ view.tool.from ? view.tool.from.code + ' to …' : 'Pick two' }}</b>
            </button>
            <button
                v-if="view.level === 'surface' && view.site"
                type="button"
                class="exit-focus"
                :title="
                    view.tool?.active
                        ? 'Cancel measurement and exit focus'
                        : 'You can also select the same building again to exit focus'
                "
                @click="visit( planetPath( view.planet, null, view.landed ) )"
            >
                <MapIcon name="close" />
                <span>Exit focus</span>
            </button>
            <button
                v-if="subgraph"
                class="restore-all"
                title="Full map"
                aria-label="Full map"
                @click="emit( 'full-map' )"
            >
                <MapIcon name="galaxy" />
                <span>Full map</span>
            </button>
            <button
                v-if="mapOnly"
                class="restore-panel"
                aria-label="Show details"
                type="button"
                @click="restorePanel"
            >
                <MapIcon name="list" />
                <span>Details</span>
            </button>
            <span v-if="view.tool" role="status" class="sr-only">
                {{ view.tool.active ? view.tool.instruction : '' }}
            </span>
            <span class="star-hint" v-if="view.tool?.active">{{ view.tool.instruction }}</span>
            <span class="star-hint" v-else-if="readout">{{ readout }}</span>
            <span class="star-hint" v-else-if="maps">
                Select a planet to track it · Select a label to open its surface
            </span>
            <span class="star-hint" v-else-if="voyage">
                Select a planet to open a paper · Select a link to read its source
            </span>
            <span class="star-hint" v-else-if="comparing">
                Rotate each planet separately · Select a building on each surface
            </span>
            <span class="star-hint" v-else-if="view.citations">
                Arrows point to the cited paper · Select an arrow to see its source
            </span>
            <span class="star-hint" v-else-if="walking">
                Select a stop to turn the globe · Select a building for the result
            </span>
            <span class="star-hint" v-else-if="view.resultPath">
                Path diagram · Select a line for the source
            </span>
            <span class="star-hint" v-else-if="view.linked">
                Link diagram · Select a line for the source
            </span>
            <span class="star-hint" v-else-if="view.measure">
                {{
                    view.landed
                        ? 'Two buildings in the grid · The angle applies to the globe'
                        : 'Select the angle for the chart or a building for its result'
                }}
            </span>
            <span class="star-hint" v-else-if="view.mention">
                Select a building for its result or the arrow for the passage
            </span>
            <span class="star-hint" v-else-if="view.bridge">
                {{ countLabel( view.bridge.count, 'paper' ) }} ·
                {{ countLabel( links.length, 'link' ) }}
                <template v-if="links.length">· Select a line to see its source</template>
            </span>
            <span class="star-hint" v-else-if="view.topic">
                {{ countLabel( view.topic.rows.length, 'paper' ) }} ·
                {{ countLabel( view.topic.groups.length, 'system' ) }} ·
                {{ countLabel( links.length, 'link' ) }}
            </span>
            <span class="star-hint" v-else-if="timeline">
                Through {{ view.year }} · {{ countLabel( timeline.records.length, 'paper' ) }} ·
                {{ countLabel( links.length, 'link' ) }}
            </span>
            <span class="star-hint" v-else-if="view.checks">
                {{
                    view.system
                        ? 'Select a planet to inspect its results'
                        : 'Select a star to see the checks for each paper'
                }}
            </span>
            <span class="star-hint" v-else-if="view.collection">
                <template v-if="view.collection.target">
                    Select a planet to compare it with {{ view.planet.id }}
                </template>
                <template v-else-if="view.collection.origin">
                    Select the planet to open its result
                </template>
                <template v-else>Select a planet and save a result</template>
            </span>
            <span class="star-hint" v-else-if="matches">
                {{ countLabel( visibleMatches, 'matching result' ) }} · Gold markers
            </span>
            <span class="star-hint" v-else-if="quality === 'fallback'" role="status">
                Simplified view · WebGL unavailable
            </span>
            <span class="star-hint" v-else-if="view.site">
                {{ view.site.code }} · {{ view.site.statusLabel }} · Version
                {{ view.site.claim.version }}
            </span>
            <span class="star-hint" v-else-if="view.link">{{ linkSystems }}</span>
            <span class="star-hint" v-else-if="view.trace?.count">
                {{ countLabel( view.trace.legs.length, 'step' ) }} · Select a line to inspect its
                source
            </span>
            <span class="star-hint" v-else-if="view.plan">
                Select a planet to add a stop · Select a line for its source
            </span>
            <span class="star-hint" v-else-if="view.neighbors">
                Select an outer planet to see its links with {{ view.planet.id }}
            </span>
            <span class="star-hint" v-else-if="view.landed">
                T = theory · N = numerical work and experiments
            </span>
            <span
                class="star-hint"
                v-else-if="view.level === 'surface' && showArrows && view.planet.mentions.length"
            >
                Drag to rotate · Gold arrows open text mentions
            </span>
            <span class="star-hint" v-else-if="view.level === 'surface'">
                Drag to rotate · Select a building to read its result
            </span>
            <span class="star-hint" v-else-if="view.level === 'system'">
                Larger planets have more results
            </span>
            <span class="star-hint" v-else-if="overview">
                <span class="overview-tip">
                    Drag to rotate
                    <span>· Scroll to zoom</span>
                </span>
            </span>
        </div>

        <RouteFlight
            v-if="voyage"
            ref="scene"
            :atlas="atlas"
            :voyage="voyage"
            @visit="visit"
            @move="parallax"
            @pick="modal( 'path' )"
        />
        <CompareMaps
            v-else-if="maps"
            ref="scene"
            :atlas="atlas"
            :maps="maps"
            :papers="data.papers"
            :subset="subgraph"
            :routes="routes"
            :locatable="mapPapers?.has( maps.from )"
            @visit="visit"
            @locate="locate"
        />
        <ComparePlanets
            v-else-if="comparing"
            ref="scene"
            :atlas="atlas"
            :view="view"
            :routes="routes"
            :records="records"
            @visit="visit"
            @open="open"
            @pick="modal( 'compare' )"
            @links="modal( 'sources' )"
            @common="modal( 'common' )"
            @path="modal( 'path' )"
        />
        <GalaxyScene
            v-else-if="papers.length"
            ref="scene"
            :cameras="cameras"
            :atlas="atlas"
            :view="sceneView"
            :routes="routes"
            :selection="selection"
            :preview="preview"
            :show-routes="!view.collection && showRoutes"
            :show-ids="idsVisible"
            :show-arrows="walking || showArrows"
            :skip-label="openPanel && !mapOnly ? 'Skip to details' : 'Skip to map controls'"
            @skip="openPanel && !mapOnly ? panel?.focus() : focusControls()"
            @label-space="labelSpace = $event"
            @visit="visit( $event, true )"
            @zoom="zoom = $event"
            @quality="quality = $event"
            @move="parallax"
            @inspect="readout = $event"
            @passage="showPassage"
            @locations="modal( 'locations' )"
            @peer="peer = $event"
            @pin="pinPapers"
            @drawn="drawn = $event"
            @reset-pair="beforeFit = null"
            @hemisphere="farPlots = $event"
            @mark="marking = $event"
            @surface="toggleLinks( false )"
        />
        <p v-else class="star-empty" role="status">
            No papers are visible in this view. Select 2D to change the paper scope.
        </p>
        <p v-if="view.unavailable" role="status" class="star-notice">
            This location is unavailable in the current map.
            <button @click="visit( galaxyHome )">Show galaxy</button>
        </p>
        <GalaxyPanel
            v-if="openPanel"
            v-show="!mapOnly"
            :key="panelKey"
            ref="panel"
            :view="view"
            :atlas="atlas"
            :routes="routes"
            :notes="data.groupNotes"
            :locatable="mapPapers?.has( view.planet?.id )"
            :enabled="enabled"
            :show-links="showingLinks"
            :selection="selection"
            :drawn="drawn"
            :fitted="!!beforeFit"
            :peer="peer"
            :far-plots="farPlots"
            :show-arrows="showArrows"
            @toggle-arrows="showArrows = !showArrows"
            :expanded="expanded"
            @open="open"
            @visit="visit"
            @pin="pinPapers"
            @fit-pair="fitPair"
            @close="up"
            @preview="preview = $event"
            @expand="expanded = !expanded"
            @expand-map="expandMap"
            @skip="focusControls"
            @links="toggleLinks"
            @highlight="highlight = $event"
            @mark="marking = $event"
            @toggle-type="toggleType"
            @pick="modal( 'path' )"
            @compare="modal( 'compare' )"
            @experiment="modal( 'experiment' )"
            @locations="modal( 'locations' )"
            @matrix="modal( 'matrix' )"
            @locate="locate"
        />

        <footer
            v-if="!comparing && !voyage && !maps"
            ref="controls"
            class="star-tools"
            :class="{ 'with-timeline': timeline, 'with-stops': itinerary }"
        >
            <button
                v-if="
                    !view.link &&
                    !view.plan &&
                    !view.collection &&
                    !view.second &&
                    !view.trace &&
                    !view.citations &&
                    !view.linked &&
                    !view.resultPath &&
                    !view.mention &&
                    !view.measure &&
                    !view.checks &&
                    !timeline
                "
                class="links-control"
                type="button"
                :aria-pressed="showingLinks"
                @click="toggleLinks( !showingLinks )"
            >
                <MapIcon name="routes" />
                <span>Links</span>
                <small>{{ selection?.links?.length ?? links.length }}</small>
            </button>
            <button v-else type="button" class="links-control" @click="up">
                <MapIcon name="back" />
                {{ returnPage?.label || 'Back' }}
            </button>
            <button v-if="expanded" class="restore-stage" @click="expanded = false">
                <MapIcon name="galaxy" />
                Show map
            </button>
            <YearStrip
                v-if="timeline"
                ref="player"
                :timeline="timeline"
                @preview="scrubYear = $event"
                @year="seek"
            />
            <ReadingStops v-if="itinerary" :route="itinerary" :atlas="atlas" @visit="visit" />
            <PlanetKey
                v-if="showChecks"
                :planet="view.planet"
                :landed="view.landed"
                :collection="view.collection"
                :site="view.collection?.origin?.site || view.site"
                @explain="modal( 'signals' )"
            />
            <div v-else-if="view.resultPath" class="result-distance">
                {{ countLabel( view.resultPath.steps.length, 'step' ) }}
                <span>· Gold arrows show text mentions</span>
            </div>
            <LinkFilters
                v-else-if="
                    !itinerary &&
                    !view.checks &&
                    !view.citations &&
                    !view.linked &&
                    !view.collection &&
                    !timeline
                "
                label="Filter connections by type"
                :enabled="enabled"
                :required="view.link?.type"
                :locked="view.plan?.locked"
                @toggle="toggleType"
            />
            <button
                v-if="overview"
                type="button"
                class="toggle-routes"
                :aria-pressed="showRoutes"
                @click="showRoutes = !showRoutes"
            >
                {{ showRoutes ? 'Hide routes' : 'Show routes' }}
            </button>
            <div class="star-camera" role="group" aria-label="Galaxy camera">
                <button
                    v-if="overview"
                    type="button"
                    class="toggle-ids"
                    aria-label="Paper IDs"
                    :aria-pressed="idsVisible"
                    :title="
                        idsVisible
                            ? 'Hide paper IDs'
                            : crowded
                              ? 'Expand map to show paper IDs'
                              : 'Show paper IDs'
                    "
                    @click="toggleIds"
                >
                    IDs
                </button>
                <button
                    type="button"
                    aria-label="Zoom out"
                    class="icon-button"
                    :disabled="zoom <= 60"
                    @click="scene?.zoom( 0.8 )"
                >
                    <MapIcon name="minus" />
                </button>
                <output aria-label="Zoom level" aria-live="off">{{ zoom }}%</output>
                <button
                    type="button"
                    aria-label="Zoom in"
                    class="icon-button"
                    :disabled="zoom >= 500"
                    @click="scene?.zoom( 1.25 )"
                >
                    <MapIcon name="plus" />
                </button>
                <button
                    type="button"
                    aria-label="Reset view"
                    title="Reset view (Home)"
                    class="icon-button"
                    @click="scene?.reset()"
                >
                    <MapIcon name="focus" />
                </button>
            </div>
        </footer>
        <dialog
            ref="dialog"
            class="star-dialog"
            :class="{ 'chart-dialog': locationChart }"
            aria-labelledby="star-dialog-title"
            @close="closed"
        >
            <header>
                <h2 id="star-dialog-title">{{ dialogTitle }}</h2>
                <button
                    class="icon-button"
                    aria-label="Close dialog"
                    :autofocus="dialogMode === 'guide'"
                    @click="dialog.close()"
                >
                    <MapIcon name="close" />
                </button>
            </header>
            <GalaxyGuide v-if="dialogMode === 'guide'" :atlas="atlas" @visit="visit" />
            <BuildingLocations
                v-if="locationChart && view.planet?.sites.length > 1"
                :matrix="dialogMode === 'matrix'"
                :planet="view.planet"
                :site="view.measure?.from || view.site"
                :other="view.measure?.to"
                :landed="view.landed"
                :atlas="atlas"
                @visit="visit"
            />
            <PlanetKey
                v-if="dialogMode === 'signals' && showChecks"
                detailed
                :planet="view.planet"
                :landed="view.landed"
                :collection="view.collection"
                :site="view.collection?.origin?.site || view.site"
                @visit="( href, filter ) => visit( href, false, filter )"
            />
            <InteriorExperiment
                v-if="dialogMode === 'experiment' && hasInteriorExperiment( view.site )"
                :site="view.site"
            />
            <GalaxyDirectory
                v-if="dialogMode === 'directory'"
                :atlas="atlas"
                :highlighted="!!matches"
                @visit="( href, filter ) => visit( href, false, filter )"
            />
            <CompareSources
                v-if="comparing && ( dialogMode === 'sources' || dialogMode === 'common' )"
                :atlas="atlas"
                :view="view"
                :records="records"
                :common="dialogMode === 'common'"
                @switch="dialogMode = $event"
                @visit="visit"
            />
            <PathPicker
                v-if="dialogMode === 'path' || dialogMode === 'compare'"
                :atlas="atlas"
                :view="voyage || view"
                :enabled="enabled"
                :compare="dialogMode === 'compare'"
                @switch="dialogMode = $event"
                @visit="visit"
            />
        </dialog>
    </div>
</template>
