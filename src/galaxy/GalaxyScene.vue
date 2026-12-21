<script setup>
import { computed, nextTick, onBeforeUnmount, onMounted, ref, shallowRef, watch } from 'vue';
import { relationTypes } from '../paper-relations.js';
import { countLabel, lanes, signals } from './atlas.js';
import {
    captions,
    starRoutes,
    paperRoutes,
    neighborRoutes,
    resultRoutes,
    pairBadges,
} from './annotations.js';
import { useMapPreview } from './useMapPreview.js';
import { useStarRenderer } from './useStarRenderer.js';
import { paperLabels } from './paperLabels.js';
import { previewLanes } from './mapLanes.js';
import {
    cameraBookmark,
    cameraControls,
    faceSite,
    farSide,
    framePair,
    flightControl,
    magnified,
    savedCamera,
    showSide,
} from './camera.js';
import { approach } from './flight.js';
import { surfaceJourney } from './descent.js';
import { faceMention, mentionArc } from './mentionArc.js';
import { faceDistance, globeRuler } from './globeRuler.js';
import { previewArc } from './previewArc.js';
import GlobeRuler from './GlobeRuler.vue';
import { orbitMentions } from './orbitMentions.js';
import OrbitArrows from './OrbitArrows.vue';
import { pathLabels } from './pathLabels.js';
import { districtTags, inspectLot, turnDistrict } from './districtView.js';
import { districtArc } from './districtArc.js';
import { compassBox, inspectionFrame, orbitLabels, orbitNumbers } from './orbitLabels.js';
import FarSide from './FarSide.vue';
import DistrictFocus from './DistrictFocus.vue';
import ResultPathMap from './ResultPathMap.vue';
import {
    clamp,
    homeCamera,
    mapTargets,
    projectedBodies,
    projectedSites,
    project,
    sceneLayout,
} from './layout.js';
import {
    addStopPath,
    bridgePath,
    comparePath,
    inspectionPath,
    linkedPath,
    mentionPath,
    neighborPath,
    planetPath,
    routePath,
    savedPath,
    systemPath,
    toggleBuildingPath,
    yearPath,
} from './location.js';
import CelestialTarget from './CelestialTarget.vue';
import { buttonCenters, mapContact, tapRadius } from './mapContact.js';
import ProjectedMap from './ProjectedMap.vue';
import NeighborCard from './NeighborCard.vue';
import MapSurvey from './MapSurvey.vue';
import BuildingPreview from './BuildingPreview.vue';
import { previewDistance } from './distances.js';
import { measureClick } from './measureTool.js';

const props = defineProps( {
    atlas: { type: Object, required: true },
    view: { type: Object, required: true },
    routes: { type: Object, required: true },
    selection: Object,
    preview: String,
    showRoutes: Boolean,
    showIds: Boolean,
    showArrows: Boolean,
    skipLabel: String,
    cameras: { type: Map, default: () => new Map() },
} );
const emit = defineEmits( [
    'visit',
    'zoom',
    'quality',
    'move',
    'hemisphere',
    'mark',
    'inspect',
    'passage',
    'locations',
    'peer',
    'pin',
    'drawn',
    'reset-pair',
    'surface',
    'choose',
    'label-space',
    'skip',
] );
const stage = ref( null );
const layer = ref( null );
const pose = shallowRef( homeCamera );
const journey = shallowRef( null );
const renderPose = computed( () =>
    journey.value ? { ...pose.value, journey: journey.value } : pose.value,
);
const layout = shallowRef( null );
const listeners = new AbortController();
let observer,
    flight,
    fittedPose,
    currentKey,
    inspecting,
    visible = false,
    pendingArrival = false;
const key = computed( () => {
    const { level, system, planet, link } = props.view;
    if ( props.view.resultPath )
        return JSON.stringify( [ level, ...props.view.resultPath.nodes.map( ( row ) => row.key ) ] );
    if ( props.view.pathMentions ) return 'result-orbit/' + planet.id;
    if ( props.view.landed ) return 'land/' + planet.id;
    if ( props.view.measure ) {
        const { from, to } = props.view.measure;
        return 'distance/' + planet.id + '/' + from.code + '/' + to.code;
    }
    if ( props.view.mention ) return 'mentions/' + planet.id + '/' + props.view.mention.id;
    if ( props.view.collection?.origin ) return 'saved/' + planet.id;
    if ( props.view.topic ) return 'topics/' + props.view.topic.id;
    if ( props.view.plan ) return 'plan/' + planet.id;
    if ( props.view.bridge ) return JSON.stringify( [ level, system.name, props.view.second.name ] );
    if ( level === 'galaxy' ) return level;
    if ( level === 'link' ) return JSON.stringify( [ level, link.from, link.to ] );
    if ( level === 'linked' ) return level + '/' + props.view.linked.origin.key;
    if ( level === 'citations' ) return JSON.stringify( [ level, props.view.from, props.view.to ] );
    if ( level === 'path' ) return JSON.stringify( [ level, ...props.view.trace.ids ] );
    return level + '/' + ( planet?.id || system.name );
} );
const points = computed( () => ( layout.value ? projectedBodies( layout.value, pose.value ) : [] ) );
const labeled = computed( () => props.showIds || !!props.selection );
const targets = computed( () =>
    layout.value ? mapTargets( layout.value, pose.value, points.value, labeled.value ) : [],
);
const projections = computed( () => ( layout.value ? projectedSites( layout.value, pose.value ) : [] ) );
const sites = computed( () => projections.value.filter( ( p ) => p.visible ) );
const pins = computed( () => {
    if ( props.view.collection ) return [];
    const visible = sites.value.filter(
        ( p ) => p.x >= 0 && p.x <= layout.value.width && p.y >= 0 && p.y <= layout.value.height,
    );
    if ( props.view.level !== 'surface' && !props.view.linked ) return visible;
    // A rotation can put two buildings closer than a touch target.
    // Keep both centers clickable and omit labels which obscure a neighbor.
    return visible.map( ( pin ) => {
        const gap = Math.min(
            ...visible.map( ( item ) =>
                item === pin ? Infinity : Math.hypot( item.x - pin.x, item.y - pin.y ),
            ),
        );
        const compact = layout.value.width < 340;
        const crowded = props.view.linked
            ? gap < ( compact || pin.tagSide ? 21 : 29 )
            : !props.view.landed && !pose.value.follows && gap < ( compact ? 36 : 44 );
        const group = props.view.highlight;
        const included = group?.active ? group.results.includes( pin.site ) : undefined;
        const frame =
            pose.value.follows === pin.key && pin.cosine != null
                ? inspectionFrame( layout.value, pose.value, pin )
                : null;
        const tight = pin.cosine != null && gap < Math.max( 20, pin.r * 1.56 );
        return { ...pin, gap, crowded, included, frame, tight };
    } );
} );
const selectedLink = computed( () =>
    props.preview?.startsWith( 'r-' ) ? props.atlas.byId.get( props.preview.slice( 2 ) ) : null,
);
const sourceKey = computed( () => {
    const { neighbors, collection, trace, year, citations, ends } = props.view;
    if ( neighbors )
        return [ collection?.origin?.key, ...neighbors.rows.map( ( row ) => row.planet.id ) ].join( '/' );
    if ( trace && !trace.count ) return 'endpoints';
    if ( props.view.subset ) return year + '/' + props.view.subset.key;
    return year ?? citations?.current?.planet.id ?? ends?.map( ( end ) => end.current?.code ).join( '/' );
} );
const markers = computed( () => points.value.filter( ( p ) => p.inactive || p.fresh ) );
function systemCount( body ) {
    return body.inactive
        ? 'First paper in ' + body.firstYear
        : countLabel( body.count ?? body.system.planets.length, 'paper' );
}
const sectors = computed( () =>
    ( layout.value?.sectors || [] ).map( ( { system, points } ) => ( {
        system,
        path: points
            .map( ( position, i ) => {
                const { x, y } = project( position, layout.value, pose.value );
                return ( i ? 'L' : 'M' ) + x + ' ' + y;
            } )
            .join( ' ' ),
    } ) ),
);
const isSurface = computed( () => props.view.level === 'surface' );
const ring = computed( () => !!( props.view.neighbors || props.view.topic || props.view.bridge ) );
const arrowSize = computed( () =>
    ring.value && Math.min( layout.value.width, layout.value.height ) < 460 ? 8 : 12,
);
const selector = computed(
    () => ( props.view.tool?.from || props.view.site || props.view.choice )?.code,
);
const globe = computed(
    () =>
        isSurface.value &&
        layout.value?.level === 'surface' &&
        !layout.value.landed &&
        !props.view.mention &&
        !props.view.measure,
);
const compass = computed( () =>
    globe.value && !props.view.comparing && !props.view.site && layout.value.sites.length > 2
        ? compassBox( layout.value )
        : null,
);
// Only notify the panel when a foundation crosses the dividing meridian.
// A tall roof can still be visible after its foundation has crossed.
watch(
    () =>
        globe.value && !props.view.comparing
            ? projections.value
                  .filter( ( p ) => p.cosine < 0 )
                  .map( ( p ) => p.key )
                  .join( ' ' )
            : '',
    ( list ) => emit( 'hemisphere', new Set( list ? list.split( ' ' ) : [] ) ),
    { immediate: true },
);
const pair = computed( () => props.view.measure || props.view.mention );
const streets = computed(
    () =>
        layout.value?.landed && districtTags( layout.value, pins.value, selector.value, pair.value ),
);
function pairEnd( pin ) {
    if ( pin.site === pair.value?.from ) return 'from';
    if ( pin.site === pair.value?.to ) return 'to';
}
const spotlights = computed( () => pins.value.filter( pairEnd ) );
const ruler = computed( () => {
    const scene = layout.value;
    if (
        props.view.measure &&
        scene?.measure &&
        scene.sites[ 0 ].site === pair.value.from &&
        scene.sites[ 1 ].site === pair.value.to
    )
        return globeRuler( scene, pose.value, pins.value );
} );
const arc = computed( () => {
    const { mention } = props.view;
    if ( mention && layout.value?.landed )
        return districtArc( layout.value, pins.value, mention, streets.value );
    if ( mention && layout.value?.sites[ 0 ]?.site === mention.from )
        return mentionArc( layout.value, pose.value, pins.value );
} );
const diagram = computed( () => {
    if ( layout.value?.level === 'result-path' && props.view.resultPath )
        return pathLabels( layout.value, props.view.resultPath, points.value, pins.value );
} );
const codes = computed( () => {
    if ( streets.value ) return streets.value;
    if ( ruler.value ) return ruler.value.tags;
    if ( globe.value )
        return orbitLabels( layout.value, pose.value, pins.value, compass.value, selector.value );
    return arc.value?.tags || diagram.value?.tags;
} );
const arrows = computed( () => {
    if (
        !props.showArrows ||
        !globe.value ||
        journey.value ||
        props.view.comparing ||
        !props.view.planet.mentions.length
    )
        return [];
    return orbitMentions(
        layout.value,
        pose.value,
        pins.value,
        codes.value,
        compass.value,
        props.view.pathMentions || props.view.planet.mentions,
        selector.value,
    );
} );
const buttons = computed( () => {
    if ( !props.view.comparing && !globe.value ) return pins.value;
    if ( !arrows.value.length && !pins.value.some( ( pin ) => pin.gap < 35 ) ) return pins.value;
    const centers = buttonCenters( pins.value, layout.value, arrows.value );
    if ( !centers ) return pins.value;
    return pins.value.map( ( pin, i ) => ( {
        ...pin,
        tight: pin.tight || centers[ i ].round,
        tap: centers[ i ],
    } ) );
} );
const tags = computed( () =>
    globe.value && !props.view.comparing
        ? orbitNumbers(
              layout.value,
              pose.value,
              pins.value,
              codes.value,
              compass.value,
              arrows.value,
              selector.value,
          )
        : codes.value,
);
const passage = computed( () => arrows.value.find( ( item ) => item.key === active.value )?.mention );
const instructions =
    'Use the arrow keys to pan. Hold Shift with an arrow key to rotate. Use plus or minus to zoom.';
function choose( pin ) {
    const linked = props.view.linked;
    if ( linked && pin.key !== linked.origin.key && pin.key !== linked.target.key )
        emit( 'visit', linkedPath( linked.origin, pin ) );
    else if ( props.view.comparing ) emit( 'choose', pin.site );
    else
        emit( 'visit', toggleBuildingPath( pin.planet, props.view.site, pin.site, props.view.landed ) );
}
const charts = computed( () => {
    const { checks, system, collection } = props.view;
    if ( !checks && !collection?.origin ) return [];
    return points.value
        .filter( ( p ) => ( collection ? p.planet : !!p.planet === !!system ) )
        .map( ( p ) => ( {
            x: p.x,
            y: p.y,
            r: p.r + ( collection ? clamp( p.r * 0.36, 2, 5 ) : p.r < 10 ? 5 : 8 ),
            row: collection ? collection.byId.get( p.planet.id )?.checks : checks.byKey.get( p.key ),
        } ) )
        .filter( ( chart ) => chart.row );
} );
function checkCount( body ) {
    const row = props.view.checks?.byKey.get( body.key );
    return row
        ? ( props.view.checks.status ? row.count + ' of ' : '' ) + countLabel( row.total, 'result' )
        : '';
}
const readout = computed( () => {
    if ( props.selection ) {
        const { origin, other, byId } = props.selection;
        if ( !origin ) return 'Select a planet to pin its links';
        if ( namedResult.value ) {
            const { planet, site, links } = namedResult.value;
            return planet.id + ' ' + site.code + ' · Named in ' + countLabel( links.size, 'link' );
        }
        if ( chosenRecord.value ) return lineLabel( { link: chosenRecord.value } );
        const planet = previewBody.value?.planet;
        if ( !other && planet === origin ) return 'Select ' + origin.id + ' to open its results';
        if ( planet && planet !== origin )
            return (
                planet.name +
                ' · ' +
                countLabel( byId.get( planet.id )?.links.length || 0, 'link' ) +
                ' with ' +
                origin.id
            );
        if ( !other ) return origin.id + ' pinned · Select a second planet';
        const pair = origin.id + ' and ' + other.id;
        return direct.value.length ? pair + ' · Select a line for its source' : pair;
    }
    if ( props.view.tool && nearby.value && !props.view.tool.active ) {
        const trigger = focused.value === buildingTip.value.key ? 'Enter' : 'click';
        return 'Shift + ' + trigger + ' to measure this pair';
    }
    if ( passage.value )
        return passage.value.from.code + ' mentions ' + passage.value.to.code + ' · Read passage';
    if ( survey.value?.record || survey.value?.line?.link )
        return 'Select this line to see its source';
    if ( survey.value?.line ) return 'Select this route to see the links and sources';
    if ( survey.value?.body?.planet && quickLinks.value ) {
        if ( props.view.level === 'galaxy' && shortcut.value )
            return (
                'Select for results · P to pin links · Shift + ' + shortcut.value + ' for sources'
            );
        return shortcut.value
            ? 'Select the planet for results · Shift + ' + shortcut.value + ' for link sources'
            : 'Tap the planet for results. Select Links to see the sources.';
    }
    const link = selectedLink.value;
    if ( link )
        return (
            relationTypes[ link.type ].label +
            ' · ' +
            link.from +
            ( relationTypes[ link.type ].directed ? ' → ' : ' — ' ) +
            link.to
        );
    if ( pointedRoute.value || props.preview?.startsWith( 'b-' ) ) {
        const lane = lines.value.find( ( item ) => item.chosen );
        if ( lane ) return lineLabel( lane );
    }
    const { planet, system } = previewBody.value || {};
    const saved = props.view.collection;
    if ( planet && saved?.origin ) {
        if ( planet === saved.origin.planet ) return 'Open saved result ' + saved.origin.key;
        if ( planet === saved.target?.planet )
            return 'Compare ' + saved.origin.key + ' and ' + saved.target.key;
        const row = saved.byId.get( planet.id );
        if ( row ) return planet.id + ' · ' + countLabel( row.entries.length, 'saved result' );
    }
    if ( props.view.checks && ( planet || system ) )
        return ( system || planet ).name + ' · ' + checkCount( previewBody.value );
    if ( planet )
        return [
            planet.id,
            planet.name,
            planet.paper.year,
            countLabel( planet.sites.length, 'result' ),
        ].join( ' · ' );
    if ( system ) return [ system.name, systemCount( previewBody.value ) ].join( ' · ' );
    return '';
} );
const measuring = document.createElement( 'canvas' ).getContext( '2d' );
const widths = new Map();
const arrowStyles = { ...lanes, mixed: { color: '#b8e0ec' } };
function measure( text, size ) {
    const key = size + text;
    if ( !widths.has( key ) ) {
        if ( !measuring ) return text.length * size * 0.62;
        measuring.font = '600 ' + size + 'px system-ui, sans-serif';
        widths.set( key, measuring.measureText( text ).width );
    }
    return widths.get( key );
}

const names = computed( () => {
    if ( !layout.value || isSurface.value || props.view.resultPath )
        return { labels: [], reserved: [] };
    const bodies = props.view.checks
        ? points.value.map( ( point ) => ( { ...point, r: point.r + 8 } ) )
        : points.value;
    // The paper card identifies the origin. A second name would cover its links.
    const surveyNames =
        props.view.level === 'galaxy' && props.showRoutes && !props.view.checks && !props.preview;
    return captions(
        layout.value,
        bodies,
        labeled.value || surveyNames ? '' : active.value,
        measure,
    );
} );
const ids = computed( () =>
    labeled.value && layout.value?.level === 'galaxy'
        ? paperLabels(
              layout.value,
              points.value,
              names.value,
              badges.value,
              props.showIds ? null : props.selection,
              measure,
          )
        : [],
);
const nameButtons = computed( () => !!( props.view.linked || props.view.level === 'link' ) );
const attachedNames = computed( () => {
    const labels = labeled.value
        ? [ ...names.value.labels, ...ids.value ]
        : ring.value || nameButtons.value
          ? names.value.labels
          : [];
    return new Map( labels.map( ( label ) => [ label.body.key, label ] ) );
} );
const lines = computed( () => {
    const scene = layout.value;
    if (
        !scene ||
        scene.level !== props.view.level ||
        isSurface.value ||
        props.view.checks ||
        props.view.resultPath ||
        props.selection
    )
        return [];
    const link = selectedLink.value;
    if ( props.view.linked ) {
        const hoveredPin = props.view.linked.origin.targets.some( ( row ) => row.key === active.value );
        return resultRoutes(
            scene,
            sites.value,
            props.view.linked,
            pointedRoute.value || hoveredPin ? active.value : '',
            names.value.reserved,
            measure,
        );
    }
    if ( props.view.neighbors || props.view.citations ) {
        // A route change reaches this watcher before the next scene is laid out.
        const { neighbors, citations, planet } = props.view;
        const center = planet || citations.current?.planet;
        if ( scene.bodies[ 0 ].planet.id !== center?.id ) return [];
        return neighborRoutes(
            scene,
            points.value,
            neighbors ? neighbors.rows : citations.spokes,
            previewBody.value?.planet?.id || props.view.collection?.target?.planet.id,
            link?.id || pointedRoute.value,
        );
    }
    // Keep the other lanes in place on a complete paper map. A row can
    // appear under the pointer when the panel first opens.
    if ( link && !props.view.trace && !props.view.bridge && !props.view.topic )
        return paperRoutes( scene, points.value, [ [ link ] ], link.from, link.id );
    if ( scene.level === 'galaxy' ) {
        if ( !props.showRoutes && !props.view.second && !props.view.timeline ) return [];
        const pair = props.routes.bundles.find(
            ( { first, second } ) =>
                props.view.second &&
                [ first, second ].includes( props.view.system ) &&
                [ first, second ].includes( props.view.second ),
        );
        const shown = props.preview?.startsWith( 'b-' )
            ? props.preview.slice( 2 )
            : pointedRoute.value || pair?.key;
        const groups = targets.value
            .filter( ( p ) => p.grouped )
            .map( ( p ) => ( { x: p.x, y: p.y, r: p.hit + 2 } ) );
        return starRoutes(
            scene,
            points.value,
            props.routes.bundles,
            [ ...names.value.reserved, ...groups ],
            shown,
        );
    }
    const pairs = props.view.trace
        ? props.view.trace.legs.map( ( step ) => step.links )
        : props.routes.pairs;
    return paperRoutes(
        scene,
        points.value,
        pairs,
        previewBody.value?.planet?.id || lastPlanet.value,
        pointedRoute.value || link?.id || props.view.link?.id,
        names.value.reserved,
        measure,
    );
} );
const highlighted = computed( () => {
    const result = new Set();
    const target = props.view.collection?.target;
    if ( target ) result.add( 'p-' + target.planet.id );
    for ( const line of lines.value )
        if ( line.chosen ) {
            if ( line.link ) {
                result.add( 'p-' + line.link.from );
                result.add( 'p-' + line.link.to );
            } else {
                result.add( 's-' + line.bundle.first.name );
                result.add( 's-' + line.bundle.second.name );
            }
        }
    if ( selectedLink.value ) {
        result.add( 'p-' + selectedLink.value.from );
        result.add( 'p-' + selectedLink.value.to );
    }
    return result;
} );
const badges = computed( () => lines.value.filter( ( line ) => line.badge ) );
const laneTargets = computed( () => lines.value.filter( ( line ) => line.middle && line.center ) );
const {
    active,
    hovered,
    focused,
    lastPlanet,
    pointedRoute,
    previewPin,
    previewBody,
    survey,
    adjoining,
    shortcut,
    quickLinks,
    tooltip,
    tipFor,
    pointAt: previewAt,
    leaveRoute,
    onHold,
    clear,
    dismiss,
} = useMapPreview( props, { stage, targets, lines, pins, selector, diagram, arrows } );
const mapLabels = computed( () => [ ...names.value.labels, ...ids.value ] );
// Keep system controls in place for Tab and pointer navigation. Their counts
// describe entire systems, so hide them while tracing one paper's links.
const tracing = computed(
    () => props.showRoutes && !!( props.selection?.origin || adjoining.value?.peers ),
);
const direct = computed( () =>
    tracing.value && layout.value?.level === 'galaxy'
        ? previewLanes(
              layout.value,
              points.value,
              props.selection?.pairs || props.routes.pairs,
              props.selection?.origin?.id || survey.value.body.planet.id,
              mapLabels.value,
              !!props.selection?.other,
          )
        : [],
);
const visibleBadges = computed( () =>
    props.selection?.other && direct.value.length
        ? pairBadges( layout.value, points.value, mapLabels.value, direct.value, measure )
        : badges.value,
);
const chosenRecord = computed( () =>
    props.selection?.links?.find( ( item ) => item.id === pointedRoute.value ),
);
const namedResult = computed( () => props.selection?.namedResults?.get( props.preview ) );
const pinnedPeer = computed( () => {
    const origin = props.selection?.origin;
    if ( !origin ) return;
    const link = chosenRecord.value;
    if ( link ) return link.from === origin.id ? link.to : link.from;
    const id = previewBody.value?.planet?.id;
    if ( props.selection.peers.has( id ) ) return id;
} );
function emphasizedLine( link ) {
    if ( namedResult.value ) return namedResult.value.links.has( link );
    if ( chosenRecord.value ) return chosenRecord.value === link;
    return pinnedPeer.value === link.from || pinnedPeer.value === link.to;
}
watch(
    () => ( props.selection?.origin && tracing.value ? direct.value.length : null ),
    ( count ) => emit( 'drawn', count ),
    { immediate: !!props.selection },
);
// The list covers both hemispheres. A close view may omit the control
// for the far side, or put a roof outside the frame. In either case,
// keep the preview without assigning it to a different building.
const buildingTip = computed( () => {
    if ( previewPin.value ) return previewPin.value;
    if ( !props.preview || props.preview === selector.value ) return;
    if ( props.view.tool || compass.value )
        return projections.value.find( ( p ) => p.key === props.preview );
} );
const nearby = computed( () => {
    if ( !buildingTip.value || !globe.value || props.view.comparing ) return;
    if ( props.view.tool ) return props.view.tool.readings.get( buildingTip.value.site );
    return previewDistance(
        props.view.planet,
        buildingTip.value.site,
        props.view.site || props.view.choice,
        props.view.highlight?.active ? props.view.highlight.results : undefined,
    );
} );
const neighbor = computed( () => ( nearby.value?.nearest ? nearby.value.site.code : undefined ) );
const peerBehind = computed(
    () =>
        !!nearby.value &&
        projections.value.some( ( p ) => p.site === nearby.value.site && p.cosine < 0 ),
);
const separation = computed( () => {
    if ( !nearby.value || journey.value || props.view.pathMentions ) return;
    const { pair } = nearby.value;
    return previewArc(
        layout.value,
        pose.value,
        pair,
        pins.value,
        tags.value,
        arrows.value,
        compass.value,
    );
} );
const previewObstacles = computed( () => {
    if ( !nearby.value ) return pins.value;
    return [
        ...pins.value.map( ( p ) => ( { ...p, center: p.site === nearby.value.site } ) ),
        ...Object.entries( tags.value ).map( ( [ key, tag ] ) => ( {
            ...tag,
            center:
                ( layout.value.height > 420 || !previewPin.value ) &&
                ( key === buildingTip.value.key || key === nearby.value.site.code ),
        } ) ),
        ...arrows.value.map( ( a ) => ( { ...a.marker, r: 14 } ) ),
        ...( separation.value?.obstacles || [] ),
        ...( compass.value
            ? [ { ...compass.value, center: peerBehind.value || !previewPin.value } ]
            : [] ),
    ];
} );
// A building filter can identify several results. Give the active building
// the strongest light and use the same markers in the projected map.
const lights = computed( () => {
    const { level, linked, highlight } = props.view;
    if ( props.view.collection?.origin ) return new Map( [ [ props.view.collection.origin.key, 1 ] ] );
    if ( props.view.resultPath ) {
        const line = diagram.value?.lines.find( ( line ) => line.key === active.value );
        const lit = new Map();
        for ( const row of props.view.resultPath.nodes ) {
            const focus =
                [ row.key, 'p-' + row.planet.id ].includes( active.value ) ||
                row.key === line?.a.key ||
                row.key === line?.b.key;
            lit.set( row.key, focus ? 1 : 0.5 );
        }
        return lit;
    }
    if ( level !== 'surface' && level !== 'link' && !linked ) return;
    const lit = new Map();
    if ( highlight?.active ) for ( const site of highlight.results ) lit.set( site.code, 0.62 );
    if ( linked ) {
        lit.set( linked.origin.key, 1 );
        lit.set( linked.target.key, 1 );
    }
    if ( pair.value ) {
        lit.set( pair.value.from.code, 1 );
        lit.set( pair.value.to.code, 1 );
    }
    if ( selector.value ) lit.set( selector.value, 1 );
    if ( neighbor.value && !lit.has( neighbor.value ) ) lit.set( neighbor.value, 0.65 );
    if ( passage.value ) {
        lit.set( passage.value.from.code, 1 );
        lit.set( passage.value.to.code, 1 );
    } else if ( active.value ) lit.set( active.value, 1 );
    return lit.size ? lit : undefined;
} );
const { draw, quality } = useStarRenderer( layer, layout, renderPose, () => visible, lights );
const surveyObstacles = computed( () =>
    passage.value
        ? [
              ...pins.value.map( ( p ) => ( {
                  x: p.x,
                  y: p.y,
                  r: Math.max( p.r, 12 ),
                  center: p.site === passage.value.from || p.site === passage.value.to,
              } ) ),
              ...Object.values( tags.value ),
              ...( compass.value ? [ compass.value ] : [] ),
          ]
        : [
              ...points.value.map( ( point ) =>
                  adjoining.value?.peers?.has( point.planet?.id )
                      ? { ...point, center: true }
                      : point,
              ),
              ...direct.value
                  .filter( ( line ) => line.arrow )
                  .map( ( { center } ) => ( { ...center, r: 5, arrow: true } ) ),
              ...( diagram.value?.titles || [] ),
              ...Object.values( diagram.value?.tags || {} ),
              ...mapLabels.value,
              ...( tracing.value ? [] : badges.value.map( ( item ) => item.badge ) ),
          ],
);

const peer = computed( () => {
    if ( !props.view.neighbors ) return;
    if ( props.view.collection ) {
        if ( !active.value || previewBody.value?.center ) return;
        if ( previewBody.value ) return previewBody.value.planet.id;
    }
    return lines.value.find( ( line ) => line.chosen )?.peer;
} );
// The panel lists papers for a single pin and individual records for a pair.
watch(
    () =>
        props.selection?.other
            ? namedResult.value?.key || chosenRecord.value?.id
            : pinnedPeer.value || peer.value,
    ( id ) => emit( 'peer', id || '' ),
);
watch( readout, ( text ) => emit( 'inspect', text ), { immediate: !!props.selection } );
const position = ( p ) => ( { left: p.x + 'px', top: p.y + 'px' } );
function siteButton( pin ) {
    const p = pin.tap || pin;
    const { width, height } = layout.value;
    const diameter = Math.min( tapRadius( pin ) * 2, ( pin.gap ?? Infinity ) * 1.65 );
    const size = pin.tap ? pin.tap.radius * 2 : diameter;
    // A close view can leave part of a neighboring roof outside the map.
    // Keep its keyboard outline on screen and away from the controls.
    const limit = ( a, length ) => {
        const room = Math.max( 24, 2 * Math.min( a, length - a ) );
        return room < size ? room + 'px' : undefined;
    };
    return {
        ...position( p ),
        maxWidth: limit( p.x, width ),
        maxHeight: limit( p.y, height ),
        '--anchor-x': pin.tap ? pin.x - p.x + 'px' : undefined,
        '--anchor-y': pin.tap ? pin.y - p.y + 'px' : undefined,
        '--anchor-scale': pin.tap && diameter > size ? diameter / size : undefined,
        '--signal': pin.site.signal.color,
        '--roof': pin.frame ? pin.frame.top + 'px' : undefined,
        '--base': pin.frame ? pin.frame.bottom + 'px' : undefined,
        '--foot': size + 'px',
    };
}
function pointAt( event ) {
    // Moving the camera can place a different target under a stationary pointer.
    // Show a pointer preview only when the reader moves the pointer.
    if ( !flight?.target() ) previewAt( event );
}
function jumpToLinks( event, body ) {
    // Keyboard activation of a button can drop the Shift modifier on click.
    if ( !quickLinks.value || !body.planet ) return;
    event.preventDefault();
    if ( !event.repeat ) visit( body, true );
}
function visit( body, shift ) {
    if ( props.view.collection?.origin ) {
        const { origin, target, byId } = props.view.collection;
        if ( body.center ) return emit( 'visit', planetPath( origin.planet, origin.site ) );
        if ( target?.planet === body.planet )
            return emit(
                'visit',
                comparePath( origin.planet.id, target.planet.id, [ origin.site, target.site ] ),
            );
        const result = byId.get( body.planet.id )?.current;
        if ( result ) emit( 'visit', savedPath( origin.site, result.site ) );
        return;
    }
    if ( shift && quickLinks.value && body.planet )
        return emit( 'visit', neighborPath( body.planet, props.routes.enabled ) );
    if ( props.selection && body.planet ) {
        const { origin, other } = props.selection;
        const id = body.planet.id;
        if ( !origin ) return emit( 'pin', [ id ] );
        if ( !other && body.planet === origin ) return emit( 'visit', planetPath( origin ) );
        return emit( 'pin', id === origin.id || id === other?.id ? [ origin.id ] : [ origin.id, id ] );
    }
    if ( props.view.timeline && body.system ) {
        const year = body.inactive ? body.firstYear : props.view.year;
        return emit(
            'visit',
            yearPath( year, props.routes.enabled, body.system, null, props.view.subset ),
        );
    }
    if ( props.view.neighbors ) {
        const { plan } = props.view;
        if ( plan )
            return emit(
                'visit',
                body.center ? planetPath( body.planet ) : addStopPath( plan, body.planet.id ),
            );
        if ( body.center ) return emit( 'surface' );
        const row = props.view.neighbors.rows.find( ( item ) => item.planet === body.planet );
        if ( row ) emit( 'visit', routePath( row.links[ 0 ] ) );
        return;
    }
    const checks = props.view.checks;
    if ( checks ) return emit( 'visit', inspectionPath( checks, checks.byKey.get( body.key ) ) );
    emit( 'visit', body.system ? systemPath( body.system ) : planetPath( body.planet ) );
}
function lineTarget( line ) {
    const saved = props.view.collection;
    if ( saved?.joint?.includes( line.link ) )
        return routePath( line.link, [ saved.origin.site, saved.target.site ] );
    if ( line.results )
        return routePath(
            line.link,
            line.results.map( ( item ) => item.site ),
        );
    if ( line.bundle && props.view.timeline )
        return yearPath(
            props.view.year,
            props.routes.enabled,
            line.bundle.first,
            line.bundle.second,
            props.view.subset,
        );
    return line.link
        ? routePath( line.link )
        : bridgePath( line.bundle.first, line.bundle.second, props.routes.enabled );
}
function lineLabel( line ) {
    if ( line.link ) {
        const { label, directed } = relationTypes[ line.link.type ];
        if ( line.results )
            return (
                label +
                ' · ' +
                line.results.map( ( row ) => row.planet.id + ' ' + row.site.code ).join( ' and ' )
            );
        return (
            label +
            ( directed ? ' from ' : ' between ' ) +
            line.link.from +
            ( directed ? ' to ' : ' and ' ) +
            line.link.to
        );
    }
    const { first, second, links } = line.bundle;
    const count = countLabel( links.length, 'link' );
    if ( !line.directed ) return count + ' between ' + first.name + ' and ' + second.name;
    const [ from, to ] = line.reverse ? [ second, first ] : [ first, second ];
    return count + ' from ' + from.name + ' to ' + to.name;
}
function objectLabel( body ) {
    if ( props.view.checks ) return ( body.system || body.planet ).name + ', ' + checkCount( body );
    if ( body.system ) return body.system.name + ', ' + systemCount( body );
    const { paper, matches, sites } = body.planet;
    const totalResults = ', ' + countLabel( sites.length, 'result' );
    if ( props.selection ) {
        const { origin, other, byId } = props.selection;
        const subject = paper.id + ' · ' + paper.title;
        if ( !origin ) return 'Pin links for ' + subject;
        if ( !other && body.planet === origin ) return 'Open ' + subject + totalResults;
        if ( body.planet === origin || body.planet === other )
            return 'Show all links for ' + origin.id + ' · ' + subject;
        return (
            'Select ' +
            subject +
            ', ' +
            countLabel( byId.get( paper.id )?.links.length || 0, 'link' ) +
            ' with ' +
            origin.id
        );
    }
    const saved = props.view.collection;
    if ( saved?.origin ) {
        if ( body.center ) return 'Open saved result ' + saved.origin.key + totalResults;
        const subject = paper.id + ' · ' + paper.title + totalResults;
        if ( body.planet === saved.target?.planet )
            return 'Compare ' + saved.origin.key + ' and ' + saved.target.key + ' · ' + subject;
        const total = saved.byId.get( paper.id )?.entries.length || 0;
        return 'Select ' + subject + ', ' + countLabel( total, 'saved result' );
    }
    const stop = body.step ? 'Stop ' + body.step + ', ' : '';
    if ( props.view.neighbors ) {
        const id = props.view.planet.id;
        if ( props.view.plan && !body.center )
            return (
                'Add ' +
                paper.id +
                ( props.view.plan.before ? ' before ' : ' after ' ) +
                id +
                ' · ' +
                paper.title +
                ', ' +
                paper.year +
                totalResults
            );
        return body.center
            ? 'Open the surface of ' + id + ' · ' + paper.title + totalResults
            : 'View links between ' +
                  id +
                  ' and ' +
                  paper.id +
                  ' · ' +
                  paper.title +
                  ', ' +
                  paper.year +
                  totalResults;
    }
    return (
        stop +
        paper.id +
        ' · ' +
        paper.title +
        ', ' +
        paper.year +
        totalResults +
        ( matches ? ', ' + countLabel( matches, 'matching result' ) : '' )
    );
}

function reveal( point, id ) {
    focused.value = id;
    if (
        point.x < 10 ||
        point.y < 10 ||
        point.x > layout.value.width - 10 ||
        point.y > layout.value.height - 10
    )
        move( layout.value.landed?.home || homeCamera );
}

// A new scene can start at its home pose after an independent comparison.
// In that case a change-only watcher would leave the previous zoom on screen.
watch( pose, ( next ) => emit( 'move', next ), { immediate: true } );
watch(
    // During entry the lens and camera distance change together. Keep
    // the controls on the zoom that a wheel or key press would adjust.
    () =>
        clamp( journey.value ? ( flight.target()?.zoom ?? pose.value.zoom ) : pose.value.zoom, 0.6, 5 ),
    ( zoom ) => emit( 'zoom', Math.round( zoom * 100 ) ),
    { immediate: true },
);
watch( quality, ( value ) => {
    if ( value !== 'webgl' && journey.value ) flight.finish();
    emit( 'quality', value );
} );

function move( target ) {
    flight.cancel();
    journey.value = null;
    stage.value?.style.removeProperty( '--arrival' );
    pose.value = target;
}
function turn( target, previous ) {
    const scene = layout.value;
    if ( !scene?.landed ) return move( target );
    const plot = scene.sites.find( ( item ) => item.site === props.view.site );
    move( turnDistrict( scene, plot, previous, target ) );
}
function reset() {
    if ( journey.value ) flight.finish();
    if ( props.selection?.other ) {
        fittedPose = undefined;
        emit( 'reset-pair' );
    }
    if ( pair.value && layout.value && !layout.value.landed ) {
        props.cameras.delete( key.value );
        flight.fly( pose.value, destinationPose(), 380 );
    } else {
        const plot = layout.value?.sites.find(
            ( p ) => p.site === ( props.view.choice || props.view.site ),
        );
        flight.fly( pose.value, layout.value?.landed?.home || showSide( plot ), 380 );
    }
}
function revisit() {
    if ( journey.value ) flight.finish();
    if ( props.view.site && layout.value ) flight.fly( pose.value, destinationPose(), 390 );
    else reset();
}
function flip( event ) {
    if (
        !globe.value ||
        layout.value.sites.length < 3 ||
        event?.metaKey ||
        event?.ctrlKey ||
        event?.altKey
    )
        return;
    event?.preventDefault();
    if ( event?.repeat ) return;
    if ( journey.value ) flight.finish();
    if ( document.activeElement?.matches( '.site-target' ) ) focus();
    clear();
    flight.fly( pose.value, farSide( flight.target() || pose.value ), 540 );
}
watch(
    () => props.view.choice,
    ( choice ) => {
        if ( !choice || !layout.value || currentKey !== key.value ) return;
        if ( layout.value.bodies[ 0 ].planet === props.view.planet ) reset();
    },
);
function manualPose() {
    if ( journey.value || pose.value.zoom < 0.6 || pose.value.zoom > 5 ) flight.finish();
    return pose.value;
}
function zoom( amount ) {
    move( magnified( manualPose(), amount ) );
}
async function focus( position ) {
    if ( position?.mapKey ) {
        // Route labels depend on the final camera, including after a resize.
        flight.finish();
        await nextTick();
        const buttons = stage.value?.querySelectorAll( 'button[data-map-key]' ) || [];
        const target = [ ...buttons ].find( ( item ) => item.dataset.mapKey === position.mapKey );
        if ( target ) return target.focus( { preventScroll: true } );
    }
    stage.value?.focus( { preventScroll: true } );
}
function finishForFocus( event ) {
    if ( event.target.matches( ':focus-visible' ) ) {
        hovered.value = '';
        if ( event.target !== stage.value ) flight?.finish();
    }
}
function readCamera() {
    return { ...( flight.target() || pose.value ) };
}
function bookmark() {
    const id = currentKey || key.value;
    return cameraBookmark(
        id,
        pendingArrival ? null : flight.target() || pose.value,
        props.cameras.get( id ),
        props.view.site?.claim.id,
    );
}
function restoreCamera( saved ) {
    const restored = savedCamera( saved );
    if ( restored ) {
        pendingArrival = false;
        move( restored );
    }
}
function previewPaper() {
    return previewBody.value?.planet?.id;
}
function fitPair( previous ) {
    if ( !layout.value || props.view.level !== 'galaxy' ) return;
    resize();
    const end = previous || framePair( layout.value, pose.value, props.selection.ids );
    if ( !end ) return;
    fittedPose = previous ? undefined : end;
    clear();
    flight.fly( pose.value, end, 460 );
    return true;
}
defineExpose( {
    zoom,
    reset,
    revisit,
    flip,
    focus,
    dismiss,
    previewPaper,
    fitPair,
    readCamera,
    restoreCamera,
    bookmark,
} );

function destinationPose() {
    if ( props.view.comparing || props.view.pathMentions )
        return showSide( layout.value.sites.find( ( plot ) => plot.site === props.view.choice ) );
    if ( props.view.measure && !layout.value.landed )
        return props.cameras.get( key.value ) || faceDistance( layout.value );
    if ( props.view.mention && !layout.value.landed )
        return props.cameras.get( key.value ) || faceMention( layout.value );
    const site = layout.value.sites.find( ( item ) => item.site === props.view.site );
    if ( layout.value.landed )
        return site
            ? inspectLot( site, layout.value )
            : props.cameras.get( key.value ) || layout.value.landed.home;
    return site ? faceSite( site, layout.value ) : props.cameras.get( key.value ) || homeCamera;
}

function resize() {
    if ( !stage.value ) return;
    const width = stage.value.clientWidth,
        height = stage.value.clientHeight;
    const wasVisible = visible;
    visible = width > 0 && height > 0;
    if ( !visible ) {
        flight.finish();
        return;
    }
    if (
        width === layout.value?.width &&
        height === layout.value?.height &&
        currentKey === key.value
    ) {
        if ( !wasVisible ) draw();
        return;
    }
    if ( currentKey === key.value && flight.target() ) flight.finish();
    // Changing orientation can rearrange the five systems. Keep the pair
    // centered only while the reader has not moved the camera by hand.
    const refit = currentKey === key.value && props.selection?.other && pose.value === fittedPose;
    const tracking =
        currentKey === key.value &&
        ( pose.value.follows || layout.value?.landed?.home === pose.value );
    layout.value = sceneLayout( props.atlas, props.view, width, height );
    // An ID needs room for its 25 × 24 px target, a leader and the orbit.
    // Tell the panel when the remaining map is too small for the whole set.
    if ( layout.value.level === 'galaxy' )
        emit( 'label-space', Math.floor( ( width * height ) / ( 50 * 50 ) ) );
    currentKey = key.value;
    if ( refit ) {
        fittedPose = framePair( layout.value, pose.value, props.selection.ids );
        if ( fittedPose ) move( fittedPose );
    } else if ( pendingArrival || tracking ) move( destinationPose() );
    pendingArrival = false;
}

function rememberCamera() {
    if ( !layout.value || !currentKey || inspecting ) return;
    const last = flight.target() || pose.value;
    if ( last.follows ) return;
    if ( last === homeCamera || last === layout.value.landed?.home ) props.cameras.delete( currentKey );
    else props.cameras.set( currentKey, last );
}
function sceneChange() {
    if ( !stage.value ) return;
    if ( journey.value ) flight.finish();
    const old = layout.value;
    rememberCamera();
    inspecting = !!props.view.site;
    clear();
    const same = currentKey === key.value;
    currentKey = null;
    resize();
    if ( !visible ) {
        pendingArrival = true;
        return;
    }
    if ( same ) return;
    const goal = destinationPose();
    if ( !old ) return move( goal );
    if ( quality.value === 'webgl' ) {
        const code = props.view.site?.code || pair.value?.from.code;
        const cross = surfaceJourney( old, layout.value, pose.value, goal, code );
        if ( cross ) return flight.cross( goal, cross );
    }
    const { start, follow } = approach( old, layout.value, pose.value, goal );
    flight.fly( start, goal, 590, follow );
}
watch( [ key, sourceKey, () => props.atlas ], sceneChange, { flush: 'post' } );
watch(
    pair,
    ( selected ) => {
        if ( !selected || !layout.value?.landed || currentKey !== key.value || !props.view.landed )
            return;
        if (
            ( props.view.mention && !arc.value ) ||
            !tags.value?.[ selected.from.code ] ||
            !tags.value?.[ selected.to.code ]
        )
            reset();
    },
    { flush: 'post' },
);
watch(
    () => props.view.site,
    ( site, previous ) => {
        if ( !isSurface.value || !layout.value || currentKey !== key.value ) return;
        if ( journey.value ) flight.finish();
        // Return to this camera when the reader closes the result.
        if ( site && !previous ) rememberCamera();
        inspecting = !!site;
        flight.fly( pose.value, destinationPose(), 390 );
    },
);

onMounted( () => {
    const { signal } = listeners;
    flight = flightControl( ( target, opacity = 1, crossing ) => {
        journey.value = crossing || null;
        if ( opacity < 1 ) stage.value?.style.setProperty( '--arrival', opacity );
        else stage.value?.style.removeProperty( '--arrival' );
        pose.value = target;
    }, signal );
    cameraControls( stage.value, {
        getPose: manualPose,
        move,
        turn,
        reset,
        signal,
        onHold: ( target ) => onHold( contact( target ) ),
    } );
    const contact = mapContact( stage.value, signal );
    observer = new ResizeObserver( resize );
    observer.observe( stage.value );
    sceneChange();
} );
onBeforeUnmount( () => {
    rememberCamera();
    listeners.abort();
    observer?.disconnect();
} );
</script>

<template>
    <div
        class="galaxy-stage"
        :class="{
            'is-surface': isSurface,
            'on-ground': view.landed,
            'ground-sky': journey ? journey.amount === 1 : view.landed,
            'has-neighbors': ring,
            'has-ids': labeled,
            'picking-links': selection,
            tracing,
            'linked-results': view.linked,
        }"
        ref="stage"
        tabindex="0"
        role="region"
        :aria-label="
            ( view.landed
                ? view.planet.id + ' buildings. '
                : view.comparing || view.pathMentions
                  ? view.planet.id + ' surface. '
                  : '3D star map. ' ) + instructions
        "
        :data-renderer="quality"
        :data-orbit-stop="view.pathMentions && view.planet.id + '/' + view.choice.code"
        :data-descent="journey?.code"
        @keydown.end="flip"
        @focusin="finishForFocus"
        @dragstart.prevent
        @pointermove="pointAt"
        @pointerdown.self="lastPlanet = ''"
        @pointerleave="hovered = lastPlanet = ''"
    >
        <button v-if="skipLabel" type="button" class="key-jump" @click="emit( 'skip' )">
            {{ skipLabel }}
        </button>
        <div class="star-screen" ref="layer" v-show="quality === 'webgl'" aria-hidden="true"></div>
        <ProjectedMap
            v-if="layout && quality !== 'webgl'"
            :detailed="quality === 'fallback'"
            :layout="layout"
            :pose="pose"
            :points="points"
            :sites="sites"
            :lights="lights"
        />
        <!-- Keep the old coordinates for the flight origin until the new panel
             has its width. Never bind its targets to the incoming record. -->
        <template v-if="!journey && layout && layout.level === view.level">
            <FarSide
                v-if="compass"
                :pose="pose"
                :box="compass"
                :sites="layout.sites"
                :lights="lights"
                :active="active"
                :neighbor="neighbor"
                :arc="separation?.far"
                @turn="flip()"
            />
            <OrbitArrows
                v-if="arrows.length"
                :arrows="arrows"
                :active="active"
                :tooltip="survey?.passage ? tooltip : undefined"
                @read="emit( 'visit', mentionPath( view.planet, $event ) )"
                @focus="focused = $event"
                @leave="leaveRoute"
            />
            <GlobeRuler
                v-if="ruler"
                :ruler="ruler"
                :measure="view.measure"
                @chart="emit( 'locations' )"
            />
            <svg aria-hidden="true" class="flight-lines">
                <g
                    v-if="separation?.path"
                    :data-preview-arc="nearby.site.code"
                    fill="none"
                    stroke-linecap="round"
                >
                    <path
                        :d="separation.path"
                        stroke="#031321"
                        stroke-opacity=".78"
                        stroke-width="4"
                    />
                    <path
                        :d="separation.path"
                        stroke="#f5fbff"
                        stroke-dasharray="3 6"
                        stroke-width="1.8"
                    />
                </g>
                <DistrictFocus v-if="pair && layout.landed" :plots="spotlights" />
                <g
                    v-if="arc"
                    class="mention-arc"
                    fill="none"
                    stroke-linecap="round"
                    stroke-linejoin="round"
                >
                    <path :d="arc.path" stroke="#041122ac" stroke-width="6" />
                    <path :d="arc.path" stroke="#ffe7b5" stroke-width="2" />
                    <circle
                        :cx="arc.start.x"
                        :cy="arc.start.y"
                        r="3.2"
                        fill="#ffe7b5"
                        stroke="#071524"
                        stroke-width="1.4"
                    />
                    <circle
                        v-if="arc.room > 7"
                        :cx="arc.marker.x"
                        :cy="arc.marker.y"
                        :r="Math.min( 11, arc.room - 0.65 )"
                        stroke="#ffdc98"
                        stroke-width="1.3"
                        fill="#2f2216"
                    />
                    <path
                        :transform="arc.arrow"
                        d="M-7 -7 9 0-7 7-3 0Z"
                        fill="#fff1c8"
                        stroke="#071524"
                        stroke-width="2"
                    />
                </g>
                <defs v-if="!isSurface">
                    <marker
                        v-for="( lane, type ) in arrowStyles"
                        :key="type"
                        :id="'star-arrow-' + type"
                        viewBox="0 0 10 10"
                        markerUnits="userSpaceOnUse"
                        :markerWidth="arrowSize"
                        :markerHeight="arrowSize"
                        :refX="ring ? 5 : 9"
                        refY="5"
                        orient="auto"
                    >
                        <path d="M0 0 10 5 0 10 3 5Z" :fill="lane.color" />
                    </marker>
                </defs>
                <g
                    v-for="marker in markers"
                    :key="'time-' + marker.key"
                    :transform="`translate(${marker.x} ${marker.y})`"
                    :data-arrival="marker.fresh ? marker.planet.id : undefined"
                    :data-dormant="marker.inactive ? marker.system.name : undefined"
                    fill="none"
                >
                    <template v-if="marker.inactive">
                        <circle
                            :r="marker.r * 1.4 + 3"
                            :stroke="marker.color"
                            stroke-dasharray="2 4"
                            opacity=".66"
                        />
                        <path d="M-4 0H4M0 -4V4" :stroke="marker.color" />
                    </template>
                    <template v-else>
                        <circle :r="marker.r + 4" :stroke="marker.color" opacity=".85" />
                        <path
                            :transform="`scale(${marker.r + 7})`"
                            d="M-1 0A1 1 0 0 1 0 -1M1 0A1 1 0 0 1 0 1"
                            stroke="#f4fdff"
                            stroke-width="2"
                            vector-effect="non-scaling-stroke"
                        />
                    </template>
                </g>
                <path
                    v-for="{ system, path } in sectors"
                    :key="system.name"
                    :data-sector-area="system.name"
                    :stroke="system.color"
                    :d="path"
                    class="area-arc"
                />
                <g
                    v-for="{ x, y, r, row } in charts"
                    :key="row.key"
                    :data-sectors="row.key"
                    :transform="`translate(${x} ${y}) rotate(-90)`"
                    fill="none"
                >
                    <circle
                        :r="r"
                        stroke="#040b18"
                        :stroke-width="view.collection ? ( r > 20 ? 5 : 3 ) : r > 20 ? 8 : 5"
                    />
                    <circle v-if="!row.total" :r="r" stroke="#7f94a8" stroke-dasharray="1 3" />
                    <circle
                        v-for="part in row.sectors"
                        :key="part.key"
                        :r="r"
                        :data-sector="part.key"
                        :stroke="part.signal.color"
                        :stroke-width="view.collection ? ( r > 20 ? 3 : 1.8 ) : r > 20 ? 5 : 3"
                        :opacity="view.checks?.status && view.checks.status !== part.key ? 0.23 : 1"
                        :pathLength="row.total"
                        :stroke-dasharray="part.n + ' ' + row.total"
                        :stroke-dashoffset="-part.start"
                    />
                    <path
                        v-if="view.checks?.status && row.count"
                        :data-highlight="row.key"
                        :stroke="signals[ view.checks.status ].color"
                        :transform="`scale(${r + 5})`"
                        d="M-1-.52V-1H-.52M.52-1H1V-.52M1 .52V1H.52M-.52 1H-1V.52"
                        vector-effect="non-scaling-stroke"
                        stroke-width="2"
                        stroke-linecap="round"
                    />
                </g>
                <g
                    v-for="line in lines"
                    :key="line.key"
                    :class="{
                        chosen: line.chosen || adjoining?.corridors?.has( line.key ),
                        dim:
                            ( line.bundle ||
                                line.peer ||
                                line.results ||
                                view.topic ||
                                view.bridge ) &&
                            !line.chosen &&
                            ( adjoining ? !adjoining.corridors?.has( line.key ) : highlighted.size ),
                    }"
                    :style="{ '--route': line.color }"
                    :data-route="line.key"
                    :data-link-record="line.results ? line.link.id : undefined"
                >
                    <path :d="line.path" class="line-glow" :stroke-width="line.width + 4" />
                    <path
                        :d="line.path"
                        class="line"
                        :class="{ bundle: line.bundle }"
                        :stroke-width="line.width"
                        :stroke-dasharray="line.dash"
                        :marker-end="
                            line.directed && !line.peer && !line.middle
                                ? 'url(#star-arrow-' + ( line.arrow || line.link.type ) + ')'
                                : undefined
                        "
                        :marker-mid="
                            ( line.peer || line.middle ) && line.directed
                                ? 'url(#star-arrow-' + line.link.type + ')'
                                : undefined
                        "
                    />
                    <path
                        class="route-target"
                        :data-map-key="'r-' + line.key"
                        :d="line.path"
                        @click="emit( 'visit', lineTarget( line ) )"
                        @pointerleave="leaveRoute"
                    />
                </g>
                <!-- Keep each clear point above the wide touch targets of nearby lines. -->
                <circle
                    v-for="line in laneTargets"
                    :key="'a-' + line.key"
                    :data-lane-anchor="line.key"
                    :data-map-key="'r-' + line.key"
                    class="lane-target"
                    :cx="line.center.x"
                    :cy="line.center.y"
                    :r="arrowSize / 2"
                    @click="emit( 'visit', lineTarget( line ) )"
                    @pointerleave="leaveRoute"
                />
                <g v-if="direct.length" aria-hidden="true" class="paper-preview">
                    <mask
                        :id="tooltip + '-gaps'"
                        maskUnits="userSpaceOnUse"
                        x="0"
                        y="0"
                        width="100%"
                        height="100%"
                    >
                        <rect width="100%" height="100%" fill="white" />
                        <circle
                            v-for="p in points"
                            :key="p.key"
                            :cx="p.x"
                            :cy="p.y"
                            :r="p.r + 3"
                            fill="black"
                        />
                        <rect
                            v-for="( p, index ) in mapLabels"
                            :key="index"
                            :x="p.x - p.w / 2"
                            :y="p.y - p.h / 2"
                            :width="p.w"
                            :height="p.h"
                            fill="black"
                        />
                    </mask>
                    <g :mask="'url(#' + tooltip + '-gaps)'">
                        <path
                            v-for="line in direct"
                            :key="line.link.id"
                            :data-preview-link="line.link.id"
                            :class="{
                                'focus-line': emphasizedLine( line.link ),
                                'quiet-line':
                                    ( pinnedPeer || chosenRecord || namedResult ) &&
                                    !emphasizedLine( line.link ),
                            }"
                            :stroke="line.color"
                            :stroke-dasharray="line.dash"
                            :marker-mid="
                                line.arrow ? 'url(#star-arrow-' + line.link.type + ')' : undefined
                            "
                            :d="line.path"
                        />
                    </g>
                    <path
                        v-for="line in selection?.origin ? direct : []"
                        :key="line.link.id"
                        class="route-target"
                        :data-map-key="'r-' + line.link.id"
                        :d="line.path"
                        @click="emit( 'visit', routePath( line.link ) )"
                        @pointerleave="leaveRoute"
                    />
                </g>
                <path
                    v-for="label in mapLabels"
                    :key="label.body.key"
                    class="leader"
                    :class="{ picked: active === label.body.key }"
                    :stroke="label.body.color"
                    :d="label.line"
                />
            </svg>
            <button
                v-for="line in visibleBadges"
                :key="line.key"
                class="route-badge"
                :data-map-key="'r-' + line.key"
                :class="{
                    chosen:
                        line.chosen ||
                        adjoining?.corridors?.has( line.key ) ||
                        chosenRecord?.id === line.key ||
                        namedResult?.links.has( line.link ),
                    muted: ( chosenRecord || namedResult ) && !emphasizedLine( line.link ),
                    count: line.bundle,
                    brief: layout.width < 650 || layout.height < 400,
                }"
                :style="{ ...position( line.badge ), '--route': line.color }"
                :aria-label="lineLabel( line )"
                :aria-describedby="tipFor( 'r-' + line.key )"
                :title="line.bundle ? undefined : lineLabel( line )"
                @pointerleave="hovered = ''"
                @focus="focused = 'r-' + line.key"
                @blur="focused = ''"
                @click="emit( 'visit', lineTarget( line ) )"
            >
                {{ line.link ? line.badge.text : line.bundle.links.length }}
            </button>
            <button
                v-if="view.timeline && view.level === 'system' && points[ 0 ]?.inactive"
                class="first-year"
                type="button"
                :style="{
                    ...position( points[ 0 ] ),
                    marginTop: Math.min( layout.height / 2 - 21, 38 + points[ 0 ].r ) + 'px',
                }"
                @click="visit( points[ 0 ] )"
            >
                {{ systemCount( points[ 0 ] ) }} →
            </button>
            <ResultPathMap
                v-if="diagram"
                :diagram="diagram"
                :active="active"
                @visit="emit( 'visit', $event )"
                @point="hovered = $event"
                @focus="focused = $event"
                @leave="leaveRoute"
            />
            <template v-else-if="!isSurface">
                <div class="orbit-targets">
                    <CelestialTarget
                        v-for="body in targets"
                        :key="body.key"
                        :body="body"
                        :caption="attachedNames.get( body.key )"
                        :with-ids="labeled"
                        :at-name="nameButtons"
                        :emphasized="
                            active === body.key ||
                            highlighted.has( body.key ) ||
                            selection?.ids.includes( body.planet?.id )
                        "
                        :class="{
                            active: active === body.key,
                            connected:
                                highlighted.has( body.key ) ||
                                adjoining?.peers?.has( body.planet?.id ) ||
                                selection?.peers?.has( body.planet?.id ),
                            pinned: body.planet && body.planet === selection?.origin,
                            partner: body.planet && body.planet === selection?.other,
                            star: body.system,
                            grouped: body.grouped,
                            match: body.match ?? ( body.planet || body.system ).matches,
                        }"
                        :data-map-key="body.key"
                        :data-planet="body.planet?.id"
                        :data-system="body.system?.name"
                        :data-planet-count="body.count ?? body.system?.planets.length"
                        :aria-label="objectLabel( body )"
                        :aria-describedby="
                            peer && !preview && body.planet?.id === peer
                                ? tooltip
                                : tipFor( body.key )
                        "
                        :aria-keyshortcuts="
                            quickLinks && body.planet
                                ? view.level === 'galaxy'
                                    ? 'Shift+Enter P'
                                    : 'Shift+Enter'
                                : undefined
                        "
                        @keydown.shift.enter.exact="jumpToLinks( $event, body )"
                        @click="visit( body, $event.shiftKey )"
                        @pointerleave="hovered = ''"
                        @focus="reveal( body, body.key )"
                        @blur="focused = ''"
                    />
                </div>
                <button
                    v-for="label in ring || labeled || nameButtons ? [] : names.labels"
                    :key="'name-' + label.body.key"
                    aria-hidden="true"
                    tabindex="-1"
                    :data-caption="label.body.key"
                    :data-map-key="label.body.key"
                    class="star-caption"
                    :class="{
                        active: active === label.body.key,
                        compact: label.compact,
                        dormant: label.body.inactive,
                        fresh: label.body.fresh,
                    }"
                    :style="{
                        ...position( label ),
                        '--tint': label.body.color,
                        width: label.w + 'px',
                        fontSize: label.font + 'px',
                    }"
                    @pointerleave="hovered = ''"
                    @mousedown.prevent
                    @click="visit( label.body, $event.shiftKey )"
                >
                    <span>{{ label.name }}</span>
                    <small v-if="!label.compact">
                        <template v-if="view.checks">{{ checkCount( label.body ) }}</template>
                        <template v-else-if="label.body.system">
                            {{ systemCount( label.body ) }}
                        </template>
                        <template v-else>
                            {{ label.body.planet.id }} · {{ label.body.planet.paper.year }}
                        </template>
                    </small>
                </button>
            </template>
            <button
                v-if="view.mention && arc?.marker"
                class="passage-jump"
                type="button"
                :style="position( arc.marker )"
                :aria-label="
                    'Read the passage where ' +
                    view.mention.from.code +
                    ' mentions ' +
                    view.mention.to.code
                "
                title="Read the passage"
                @click="emit( 'passage' )"
            />
            <button
                v-for="pin in buttons"
                :key="pin.key"
                class="site-target"
                :data-map-key="pin.key"
                :data-site="isSurface ? pin.site.code : undefined"
                :data-ruler-start="
                    view.tool?.active && view.tool.from === pin.site ? pin.key : undefined
                "
                :aria-keyshortcuts="view.tool?.readings.has( pin.site ) ? 'Shift+Enter' : undefined"
                :data-nearest="neighbor === pin.key || undefined"
                :data-mention-end="view.mention && pairEnd( pin )"
                :data-distance-end="view.measure && pairEnd( pin )"
                :data-source-site="isSurface ? undefined : pin.key"
                :data-path-plot="view.resultPath ? pin.key : undefined"
                :data-claim="pin.site.claim.id"
                :data-status="pin.site.status"
                :aria-describedby="tipFor( pin.key )"
                :aria-description="
                    view.site === pin.site && !view.tool?.active
                        ? 'Select again to exit focus.'
                        : undefined
                "
                :aria-label="
                    pin.planet.id +
                    ' · ' +
                    pin.site.code +
                    ' · ' +
                    pin.site.textTitle +
                    ' · ' +
                    pin.site.statusLabel +
                    ( pin.included ? ' · Highlighted' : '' )
                "
                :aria-pressed="
                    view.resultPath
                        ? undefined
                        : view.linked
                          ? view.linked.target.key === pin.key
                          : selector === pin.site.code
                "
                :data-highlighted="pin.included"
                :class="{
                    active: active === pin.key,
                    origin: view.linked?.origin.key === pin.key,
                    left: pin.tagSide < 0,
                    right: pin.tagSide > 0,
                    following: !!pose.follows,
                    match: pin.site.match,
                    dense:
                        isSurface &&
                        !pair &&
                        !view.landed &&
                        ( ( !globe && pin.r < 10.5 ) || pose.follows ),
                    crowded: !globe && !ruler && pin.crowded,
                    tight: pin.tight,
                    tower: pin.site.building.shape === 'tower',
                }"
                :style="siteButton( pin )"
                @pointerleave="hovered = ''"
                @focus="reveal( pin, pin.key )"
                @blur="focused = ''"
                @keydown.shift.enter.exact="measureClick( view.tool, pin.site, $event, emit )"
                @click="measureClick( view.tool, pin.site, $event, emit ) || choose( pin )"
            >
                <b v-if="pin.tight" aria-hidden="true" class="site-disk"></b>
                <span
                    v-if="( !tags || tags[ pin.key ] ) && ( !pair || pairEnd( pin ) || pin.key === active )"
                    :class="{
                        'mention-label': arc && !layout.landed,
                        'plot-label': diagram || layout.landed || globe || !!ruler,
                        compact: tags?.[ pin.key ]?.compact,
                        numbered: tags?.[ pin.key ]?.number,
                    }"
                    :style="
                        tags
                            ? {
                                  '--dx': tags[ pin.key ].dx + 'px',
                                  '--dy': tags[ pin.key ].dy + 'px',
                                  width:
                                      diagram || layout.landed || globe || ruler
                                          ? tags[ pin.key ].w + 'px'
                                          : undefined,
                                  height:
                                      diagram || layout.landed || globe || ruler
                                          ? tags[ pin.key ].h + 'px'
                                          : undefined,
                              }
                            : undefined
                    "
                >
                    <i>{{ pin.site.signal.symbol }}</i>
                    {{ pin.site.code }}
                    <small v-if="tags?.[ pin.key ]?.number">{{ tags[ pin.key ].number }}</small>
                </span>
            </button>
            <BuildingPreview
                v-if="buildingTip"
                :id="tooltip"
                :pin="buildingTip"
                :pins="previewObstacles"
                :opposite="!previewPin && buildingTip.cosine < 0 ? compass : undefined"
                :hidden-pose="!previewPin ? pose : undefined"
                :nearby="nearby"
                :peer-behind="peerBehind"
                :layout="layout"
            />
            <MapSurvey
                v-if="survey"
                :id="tooltip"
                :target="survey"
                :layout="layout"
                :view="view"
                :obstacles="surveyObstacles"
                :traces="tracing ? direct : undefined"
                :label-peers="tracing && !labeled && !view.timeline"
                :shortcut="shortcut"
            />
            <NeighborCard
                v-if="peer && !preview"
                :id="tooltip"
                :layout="layout"
                :points="points"
                :peer="peer"
                :lines="lines"
            />
        </template>
    </div>
</template>

<style scoped>
.galaxy-stage {
    position: relative;
    min-width: 0;
    min-height: 0;
    overflow: clip;
    user-select: none;
    -webkit-touch-callout: none;
    touch-action: none;
    cursor: grab;
    isolation: isolate;
}
.galaxy-stage:active {
    cursor: grabbing;
}
.galaxy-stage.ground-sky {
    background: linear-gradient(#132d49, #748fa8 41%, #1b3b50);
}
.orbit-targets {
    position: absolute;
    inset: 0;
    z-index: 4;
    pointer-events: none;
}
.flight-lines,
.galaxy-stage .celestial-target,
.galaxy-stage .star-caption,
.galaxy-stage .route-badge,
.galaxy-stage .site-target {
    opacity: var(--arrival, 1);
}
.galaxy-stage:focus-visible {
    outline: 2px solid var(--star-accent);
    outline-offset: -3px;
}
.star-screen,
.star-screen :deep(canvas),
.galaxy-stage > svg {
    position: absolute;
    inset: 0;
    width: 100%;
    height: 100%;
    pointer-events: none;
}
.flight-lines path:not(.route-target) {
    pointer-events: none;
}
.line,
.line-glow,
.leader {
    fill: none;
    stroke-linecap: round;
}
.line,
.line-glow {
    stroke: var(--route);
}
.line-glow {
    opacity: 0.055;
}
.line {
    opacity: 0.85;
}
.line.bundle {
    opacity: 0.5;
    stroke-dasharray: 2 5;
}
.chosen .line {
    opacity: 1;
}
.chosen .line-glow {
    opacity: 0.25;
}
.dim {
    opacity: 0.36;
}
.tracing .route-badge.count,
.tracing [data-route] {
    opacity: 0;
}
.paper-preview {
    fill: none;
    stroke-width: 1.6;
    stroke-linecap: round;
    opacity: 0.9;
    pointer-events: none;
}
.picking-links .paper-preview {
    stroke-width: 2;
    opacity: 1;
}
.paper-preview .focus-line {
    stroke-width: 2.8;
    filter: drop-shadow(0 0 4px #83d6fa7a);
}
.paper-preview .quiet-line {
    opacity: 0.2;
}
.paper-preview .route-target {
    stroke-width: 10;
}
.leader {
    stroke-width: 1;
    opacity: 0.68;
}
.leader.picked {
    stroke-width: 2;
    opacity: 1;
}
.area-arc {
    fill: none;
    stroke-linecap: round;
    stroke-width: 1.6;
    opacity: 0.68;
}
.has-neighbors .route-target {
    stroke-width: 10;
}
.linked-results .route-target {
    stroke-width: 12;
}
.linked-results .dim {
    opacity: 0.62;
}
.galaxy-stage .celestial-target.labeled,
.has-neighbors .celestial-target {
    overflow: visible;
}
.has-neighbors :deep(.star-caption:not(.primary)) {
    color: var(--tint);
}
.has-neighbors :deep(.star-caption.active),
.has-neighbors :deep(.star-caption.primary) {
    color: #fff;
    background: #061020c9;
    outline: 1px solid var(--tint);
    border-radius: 4px;
}
.has-neighbors :deep(.star-caption.primary) {
    letter-spacing: 0.03em;
    padding-block: 0.14em;
}
.route-target {
    fill: none;
    stroke: transparent;
    stroke-width: 18;
    pointer-events: stroke;
    cursor: pointer;
}
.lane-target {
    fill: transparent;
    pointer-events: all;
    cursor: pointer;
}
.galaxy-stage button:where(:not(.key-jump)) {
    position: absolute;
    padding: 0;
    transform: translate(-50%, -50%);
    background: transparent;
    border: none;
    color: #fff;
    line-height: 1.22;
    touch-action: none;
}
.galaxy-stage .first-year {
    z-index: 7;
    font-size: 13px;
    color: var(--star-accent);
    padding: 9px 14px;
    white-space: nowrap;
    background-color: #0d2037e6;
    border: 1px solid var(--star-edge);
}
.site-target::after {
    position: absolute;
    inset: -3px;
    border: 1px solid var(--tint, var(--signal));
    border-radius: 50%;
    pointer-events: none;
}
.site-target.active::after,
.site-target.origin::after,
.site-target[aria-pressed='true']::after {
    content: '';
    outline: 1px dotted #ffffffa3;
    outline-offset: 4px;
    box-shadow: 0 0 12px #a3eaff63;
}
.on-ground .site-target:is(.active, [aria-pressed='true'])::after {
    content: none;
}
.site-target[data-nearest]:not([aria-pressed='true'])::after {
    content: '';
    border-style: dashed;
    border-color: #f6f9ff;
}
.site-target[data-ruler-start]::after {
    outline: 2px dashed white;
    outline-offset: 4px;
}
.site-target.match::before {
    content: '';
    position: absolute;
    inset: 0;
    border: 2px solid #ffdc8f;
}
.galaxy-stage :deep(.star-caption) {
    z-index: 6;
    text-align: center;
    text-shadow:
        0 1px 5px #030813,
        0 1px 9px #010814,
        0 0 15px #020813;
}
.galaxy-stage :deep(.star-caption > span) {
    font:
        600 1em/1.22 system-ui,
        sans-serif;
    text-wrap: balance;
    overflow-wrap: anywhere;
    letter-spacing: -0.01em;
    display: -webkit-box;
    -webkit-box-orient: vertical;
    -webkit-line-clamp: 3;
    overflow: hidden;
}
/* Short labels can cross the core of a bright star on a phone. A tight
   outline keeps the letterforms readable through a camera rotation. */
.galaxy-stage :deep(.star-caption.compact) {
    text-shadow:
        0 -1px 2px #010812,
        0 1px 2px #010812,
        1px 0 2px #010812,
        -1px 0 2px #010812,
        0 0 8px #010814;
}
.galaxy-stage :deep(.star-caption.mono > span) {
    font-family: var(--star-mono);
    white-space: nowrap;
}
.galaxy-stage :deep(.star-caption.dormant) {
    color: var(--star-muted);
}
.galaxy-stage :deep(.star-caption.fresh.compact) {
    color: #fff;
    background: #061322ea;
    border: 1px solid var(--tint);
    border-radius: 4px;
}
.galaxy-stage :deep(.star-caption.active),
.galaxy-stage :deep(.star-caption:hover) {
    color: var(--tint);
}
.galaxy-stage :deep(.star-caption small) {
    display: block;
    margin-top: 4px;
    font: 600 11px/1.3 var(--star-mono);
    letter-spacing: 0.11em;
    text-transform: uppercase;
    color: var(--tint);
}
.galaxy-stage .route-badge {
    z-index: 3;
    font-size: 12px;
    font-weight: 600;
    color: var(--route);
    background: #071426ec;
    border: 1px solid color-mix(in srgb, var(--route) 52%, transparent);
    padding: 7px 11px;
    white-space: nowrap;
}
.galaxy-stage .route-badge.brief:not(.count) {
    padding: 4px 5px;
    font-size: 11px;
    min-height: 24px;
}
.galaxy-stage .route-badge.count {
    border-radius: 50%;
    font: 500 11px/1 var(--star-mono);
    height: 26px;
    width: 26px;
    padding: 0;
}
.galaxy-stage .route-badge.muted:not(:hover, :focus-visible) {
    opacity: 0.6;
}
.galaxy-stage .route-badge.chosen,
.galaxy-stage .route-badge:hover {
    border-color: var(--route);
    background: #10283c;
    box-shadow: 0 0 18px color-mix(in srgb, var(--route) 30%, transparent);
    z-index: 7;
}
.site-target {
    --anchor-x: 0px;
    --anchor-y: 0px;
    width: var(--foot);
    height: var(--foot);
    z-index: 4;
    border-radius: 50%;
}
.site-target::before,
.site-target::after {
    translate: var(--anchor-x) var(--anchor-y);
    scale: var(--anchor-scale, 1);
    pointer-events: none;
}
/* A rounded button can still catch a tap in its rectangular corners in
   WebKit. Clip the hit area only, so the label can extend past the roof. */
.site-target.tight {
    pointer-events: none;
}
.site-target.tight .site-disk {
    position: absolute;
    inset: 0;
    clip-path: circle(50%);
    pointer-events: auto;
}
.site-target.tight .plot-label {
    pointer-events: auto;
}
.galaxy-stage .passage-jump {
    z-index: 7;
    width: 25px;
    height: 25px;
    border-radius: 50%;
}
.galaxy-stage .passage-jump:hover {
    outline: 1px solid #ffebbd;
    box-shadow: 0 0 14px #ffd38788;
}
.site-target[data-mention-end] span:not(.plot-label) {
    font-size: 13px;
    padding: 4px 7px;
    font-weight: 650;
}
.site-target[data-mention-end] .mention-label,
.site-target .plot-label {
    top: calc(50% + var(--dy) + var(--anchor-y));
    left: calc(50% + var(--dx) + var(--anchor-x));
    transform: translate(-50%, -50%);
}
.site-target .plot-label {
    font-size: 13px;
    line-height: 1;
    justify-content: center;
    padding: 0;
}
.site-target .plot-label.numbered {
    flex-wrap: wrap;
    align-content: center;
    row-gap: 2px;
}
.site-target .plot-label small {
    flex: 0 0 100%;
    font:
        550 12px/1.1 system-ui,
        sans-serif;
    white-space: nowrap;
}
.site-target:not(.active, [aria-pressed='true'], [data-highlighted='true']) .plot-label small {
    color: #dfecf4;
}
.site-target .plot-label.compact {
    font-size: 11px;
}
.site-target .plot-label:not(.compact) i {
    display: inline;
}
.site-target .plot-label.compact i {
    display: none;
}
.site-target[data-mention-end] .mention-label i {
    display: inline;
}
.mention-arc {
    filter: drop-shadow(0 0 5px #ffaf5266);
}
.site-target span {
    display: inline-flex;
    gap: 4px;
    align-items: center;
    position: absolute;
    top: 100%;
    left: 50%;
    transform: translateX(-50%);
    font: 600 11px/1.3 var(--star-mono);
    color: var(--signal);
    background: #030e1bf0;
    border: 1px solid color-mix(in srgb, var(--signal) 64%, transparent);
    border-radius: 4px;
    padding: 2px 4px;
}
.site-target i {
    font-style: normal;
}
.site-target.dense:not(.active, [aria-pressed='true'], :focus-visible) span {
    display: none;
}
.site-target.crowded span {
    display: none;
    pointer-events: none;
}
.site-target.active,
.site-target[aria-pressed='true'] {
    z-index: 6;
}
.site-target.active span,
.site-target.origin span,
.site-target[data-highlighted='true'] span,
.site-target[aria-pressed='true'] span {
    color: #041420;
    background: var(--signal);
}
.site-target[data-highlighted='true'] span {
    z-index: 1;
}
.site-target[data-highlighted='true']:not([aria-pressed='true'], .following)::after {
    content: '';
    inset: -2px;
    border: 2px solid var(--signal);
    box-shadow:
        0 0 0 2px #051328,
        0 0 17px var(--signal),
        inset 0 0 8px var(--signal);
}
.site-target[data-highlighted='false']:not(.active, :focus-visible, [data-ruler-start]) span {
    display: none;
}
.site-target[data-highlighted='false']:not(
        .active,
        .match,
        :focus-visible,
        [data-ruler-start]
    )::before {
    content: '';
    position: absolute;
    inset: -30%;
    border-radius: 50%;
    background: radial-gradient(#03132294 30%, transparent 72%);
    pointer-events: none;
}
.site-target[aria-pressed='true'].dense::after {
    inset: -12% -8% -2%;
    border-radius: 4px;
    border-width: 2px;
    outline: none;
    mask:
        linear-gradient(to right, #000 15%, transparent 15% 85%, #000 85%),
        linear-gradient(to bottom, #000 15%, transparent 15% 85%, #000 85%);
    mask-composite: intersect;
}
/* Keep the current stop distinct from the other marked buildings even
   when all the results on the path have the same assessment. */
[data-orbit-stop] .site-target[data-highlighted='true']:not([aria-pressed='true'])::after {
    border-width: 1px;
    box-shadow:
        0 0 0 1px #041425,
        0 0 8px var(--signal);
}
[data-orbit-stop] .site-target[aria-pressed='true']::after {
    inset: -8%;
    border: max(2px, calc(var(--foot) * 0.034)) solid white;
    border-radius: 15%;
    outline: 1px solid #001021;
    outline-offset: 0;
    box-shadow: inset 0 0 0 1px #001021;
    mask:
        linear-gradient(to right, #000 23%, transparent 23% 77%, #000 77%),
        linear-gradient(to bottom, #000 23%, transparent 23% 77%, #000 77%);
    mask-composite: intersect;
}
[data-orbit-stop] .site-target[aria-pressed='true'] .plot-label {
    border-color: white;
    box-shadow: 0 0 0 1px #001021;
}
.galaxy-stage[data-renderer='webgl'] .site-target[aria-pressed='true'].following::after {
    top: calc(50% - var(--roof) - 5%);
    bottom: calc(50% - var(--base) - 5%);
}
.site-target[aria-pressed='true'].dense span:not(.plot-label) {
    top: calc(100% + 6px);
    font-size: 12px;
    padding: 3px 7px;
}

.linked-results .site-target.left span,
.linked-results .site-target.right span {
    top: 50%;
    left: calc(100% + 3px);
    transform: translateY(-50%);
}
.linked-results .site-target.left span {
    left: auto;
    right: calc(100% + 3px);
}
@media (max-width: 650px), (max-height: 570px) {
    .site-target span {
        font-size: 10px;
        padding: 1px 3px;
        top: calc(100% - 2px);
    }
    .site-target i {
        display: none;
    }
    .galaxy-stage :deep(.star-caption small) {
        font-size: 10px;
        margin-top: 2px;
    }
}
</style>
