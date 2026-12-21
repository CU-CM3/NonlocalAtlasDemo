<script>
// Load the instructions with the 3D scene only when this view is requested.
export { default as SpaceGuide } from './SpaceGuide.vue';
</script>

<script setup>
import {
    computed,
    nextTick,
    onBeforeUnmount,
    onMounted,
    reactive,
    ref,
    shallowRef,
    watch,
} from 'vue';
import SpacePaperDetails from './SpacePaperDetails.vue';
import SpacePaperSummary from './SpacePaperSummary.vue';
import SpaceSelectionBar from './SpaceSelectionBar.vue';
import SelectPapersButton from './SelectPapersButton.vue';
import { bindMapTouch } from '../map-touch.js';
import { bindSpaceNavigation, panDistance } from '../space-navigation.js';
import { paperGroupLayout, paperGroupName } from '../paper-groups.js';
import { groupConnections, relationDirection, relationTypes } from '../paper-relations.js';
import { paperHref } from '../router/index.js';
import { yearAxisTicks } from '../year-axis.js';
import { connectionFrame, previewBounds, visibleMarkerPosition } from '../marker-visibility.js';
import { hitRadius, markerTarget } from '../marker-targets.js';
import { spaceLabels } from '../space-labels.js';

const props = defineProps( {
    years: { type: Object, required: true },
    papers: { type: Array, required: true },
    connections: { type: Array, required: true },
    tones: { type: Map, required: true },
    matchCounts: Map,
    locateRequest: Object,
    savedCamera: Object,
    subgraph: Boolean,
    draft: Set,
    draftLinks: Set,
} );
const emit = defineEmits( [
    'open-paper',
    'open-connection',
    'show-in-2d',
    'save-camera',
    'start-selection',
    'toggle-paper',
    'clear-selection',
    'cancel-selection',
    'view-subgraph',
    'full-map',
    'browse-papers',
] );
const scene = ref( null );
const width = ref( 800 );
const height = ref( 550 );
// The center uses viewport fractions so panning survives a resize.
const defaultCamera = { yaw: -0.32, pitch: 0.72, zoom: 1, centerX: 0.5, centerY: 0.5 };
const camera = reactive( { ...defaultCamera, ...props.savedCamera } );
const hovered = ref( null );
const focused = ref( null );
const held = ref( null );
const selected = ref( null );
const details = ref( null );
const tracedRow = computed( () => details.value?.tracedRow );
const tracedPaperId = computed( () => tracedRow.value?.neighbor.id );
const pinnedLink = computed( () => details.value?.pinnedLink );
const beforeFit = shallowRef( null );
let keepFitted = false;
const preview = ref( null );
const focusPreviewDismissed = ref( false );
const panel = computed( () => details.value?.$el );
const panelBounds = shallowRef( null );
const previewSize = shallowRef( null );
const trail = ref( [] );
const papersById = computed( () => new Map( props.papers.map( ( paper ) => [ paper.id, paper ] ) ) );
const selectedPaper = computed( () => papersById.value.get( selected.value ) );
const previousPaper = computed( () => papersById.value.get( trail.value.at( -1 )?.id ) );
const activePaper = computed(
    () =>
        selectedPaper.value ||
        papersById.value.get( hovered.value ) ||
        papersById.value.get( focused.value ),
);
const activeId = computed( () => activePaper.value?.id );
function touchesPaper( link, id ) {
    return link.from === id || link.to === id;
}
const selectedLinks = computed( () =>
    props.connections.filter( ( link ) => touchesPaper( link, selected.value ) ),
);
const neighbors = computed(
    () => new Set( selectedLinks.value.flatMap( ( link ) => [ link.from, link.to ] ) ),
);
function lineOpacity( link ) {
    if ( props.draftLinks ) return props.draftLinks.has( link.id ) ? 1 : 0.07;
    if ( activeId.value ) return touchesPaper( link, activeId.value ) ? 0.9 : 0.07;
    return props.subgraph ? 0.8 : 0.25;
}
function showArrow( link ) {
    if ( !relationTypes[ link.type ].directed ) return false;
    if ( tracedRow.value ) return tracedRow.value.link.id === link.id;
    if ( props.draftLinks ) return props.draftLinks.has( link.id );
    return props.subgraph || touchesPaper( link, selected.value );
}
// Separate parallel relationships so a citation cannot hide a framework or comparison.
const offsets = computed( () => {
    const result = new Map();
    if ( props.subgraph ) {
        for ( const pair of groupConnections( props.connections ).values() ) {
            if ( pair.length < 2 ) continue;
            pair.forEach( ( link, i ) => {
                const direction = link.from === pair[ 0 ].from ? 1 : -1;
                result.set( link.id, direction * 4 * ( i - ( pair.length - 1 ) / 2 ) );
            } );
        }
    }
    return result;
} );
function separateLink( link, from, to ) {
    const offset = offsets.value.get( link.id );
    if ( !offset || tracedRow.value ) return;
    const dx = to.x - from.x;
    const dy = to.y - from.y;
    const scale = offset / Math.max( 1, Math.hypot( dx, dy ) );
    return `translate(${-dy * scale} ${dx * scale})`;
}
watch( papersById, ( papers ) => {
    if ( !papers.has( selected.value ) ) selected.value = null;
    trail.value = selected.value ? trail.value.filter( ( entry ) => papers.has( entry.id ) ) : [];
} );
const layout = computed( () => paperGroupLayout( props.papers, width.value < height.value ) );

const drawing = computed( () => {
    const { groups, positions } = layout.value;
    const w = Math.max( 1, ...groups.map( ( g ) => g.x + g.w ) );
    const h = Math.max( 1, ...groups.map( ( g ) => g.y + g.h ) );
    const depth = Math.max( w, h ) * 0.38;
    const cy = Math.cos( camera.yaw );
    const sy = Math.sin( camera.yaw );
    const cp = Math.cos( camera.pitch );
    const sp = Math.sin( camera.pitch );

    function rotate( x, y, z ) {
        const across = x * cy - y * sy;
        const forward = x * sy + y * cy;
        return { x: across, y: forward * sp - z * cp, distance: forward * cp + z * sp };
    }
    // Fit the projected corners of the volume before applying the user's zoom.
    const corners = [];
    for ( const x of [ 0, w ] )
        for ( const y of [ 0, h ] ) for ( const z of [ 0, depth ] ) corners.push( rotate( x, y, z ) );
    const xs = corners.map( ( p ) => p.x );
    const ys = corners.map( ( p ) => p.y );
    const left = Math.min( ...xs );
    const top = Math.min( ...ys );
    const spanX = Math.max( ...xs ) - left;
    const spanY = Math.max( ...ys ) - top;
    const scale =
        camera.zoom *
        Math.min( Math.max( 1, width.value - 84 ) / spanX, Math.max( 1, height.value - 42 ) / spanY );
    function project( x, y, z ) {
        const point = rotate( x, y, z );
        return {
            x: width.value * camera.centerX + ( point.x - left - spanX / 2 ) * scale,
            y: height.value * camera.centerY + ( point.y - top - spanY / 2 ) * scale,
            distance: point.distance,
        };
    }
    const plates = groups.map( ( { name, x, y, w, h } ) => {
        const corners = [
            [ x, y ],
            [ x + w, y ],
            [ x + w, y + h ],
            [ x, y + h ],
        ].map( ( [ a, b ] ) => project( a, b, 0 ) );
        const points = corners.map( ( p ) => p.x + ',' + p.y ).join( ' ' );
        const center = project( x + w / 2, y + h / 2, 0 );
        // Leave labels off plates that look narrow at the current rotation.
        const labelWidth =
            Math.max( ...corners.map( ( p ) => p.x ) ) - Math.min( ...corners.map( ( p ) => p.x ) );
        const showName = width.value >= 640 && sp > 0.3 && labelWidth > name.length * 6.5 + 12;
        return { name, points, center, showName };
    } );
    const { first, last } = props.years;
    const nodes = props.papers
        .map( ( paper ) => {
            const box = positions.get( paper.id );
            const x = box.x + box.w / 2;
            const y = box.y + box.h / 2;
            const z = last === first ? 0 : ( depth * ( paper.year - first ) ) / ( last - first );
            return { paper, ...project( x, y, z ), foot: project( x, y, 0 ) };
        } )
        .sort( ( a, b ) => a.distance - b.distance );
    for ( const node of nodes ) node.target = markerTarget( node, nodes );
    const byId = new Map( nodes.map( ( node ) => [ node.paper.id, node ] ) );
    const links = props.connections.map( ( link ) => ( {
        link,
        from: byId.get( link.from ),
        to: byId.get( link.to ),
    } ) );
    // Keep the year scale on the left edge of the projected map as it rotates.
    const axisX = cy < 0 ? w : 0;
    const axisY = sy > 0 ? h : 0;
    const start = project( axisX, axisY, 0 );
    const end = first === last ? start : project( axisX, axisY, depth );
    return { plates, nodes, byId, links, start, end };
} );
const activeNode = computed( () => drawing.value.byId.get( activeId.value ) );
const pickedNodes = computed( () =>
    props.draft ? drawing.value.nodes.filter( ( node ) => props.draft.has( node.paper.id ) ) : [],
);
const previewNode = computed( () => {
    const id = held.value || hovered.value || ( !focusPreviewDismissed.value && focused.value );
    if ( !id || id === selected.value ) return;
    const node = drawing.value.byId.get( id );
    if ( node && node.x >= 0 && node.x <= width.value && node.y >= 0 && node.y <= height.value )
        return node;
} );
const previewPaper = computed( () => previewNode.value?.paper );
const previewLinks = computed( () =>
    previewPaper.value
        ? selectedLinks.value.filter( ( link ) => touchesPaper( link, previewPaper.value.id ) )
        : [],
);
const previewRelation = computed( () => {
    if ( !selectedPaper.value || !previewPaper.value ) return;
    const [ link, ...more ] = previewLinks.value;
    if ( !link ) return 'No direct connection shown';
    const direction = relationDirection( link, previewPaper.value.id );
    const name = selectedPaper.value.mapLabel || selectedPaper.value.shortTitle;
    const text = relationTypes[ link.type ].directed
        ? `${direction} ${name}`
        : `${direction} with ${name}`;
    return more.length ? `${text} · ${more.length} more` : text;
} );
const previewBox = computed( () => {
    if ( !previewNode.value || !previewSize.value ) return;
    return previewBounds(
        previewNode.value,
        drawing.value.nodes,
        width.value,
        height.value,
        previewSize.value,
        panelBounds.value,
        [ activeNode.value, drawing.value.byId.get( tracedPaperId.value ) ].filter( Boolean ),
    );
} );
const previewStyle = computed( () => {
    // A landscape phone can have space only to the left of the inspector.
    const side = panelBounds.value?.left;
    const maxWidth = side >= 200 ? `${Math.floor( side ) - 22}px` : undefined;
    const bounds = previewBox.value;
    if ( !bounds ) return { maxWidth, visibility: 'hidden' };
    return {
        maxWidth,
        transform: `translate(${bounds.left}px, ${bounds.top}px)`,
        maxHeight: `${bounds.maxHeight}px`,
    };
} );
// Allow extra lines on narrow cards and reserve two lines for the connection.
const previewHeight = computed( () => {
    if ( !previewBox.value ) return Infinity;
    const scale = Math.min( 1, previewSize.value.width / 320 );
    return previewBox.value.maxHeight * scale - ( selectedPaper.value ? 48 : 0 );
} );
const compactPreview = computed( () => previewHeight.value < 260 );
const yearTicks = computed( () => {
    const { start, end } = drawing.value;
    const { first, last } = props.years;
    const length = start.y - end.y;
    const activeYear = activePaper.value?.year;
    const ticks = yearAxisTicks( first, last, length, activeYear );
    return ticks.map( ( year ) => ( {
        year,
        y: first === last ? start.y : start.y - ( length * ( year - first ) ) / ( last - first ),
        label:
            ticks.length === 1 && first !== last && activeYear == null ? `${first}–${last}` : year,
    } ) );
} );
const yearLabelWidth = computed( () => {
    const characters = Math.max( 4, ...yearTicks.value.map( ( tick ) => String( tick.label ).length ) );
    return 8 + characters * 8;
} );
const yearLabelX = computed( () => ( drawing.value.start.x >= yearLabelWidth.value ? -8 : 8 ) );
// Measure a label once in the map's typeface, outside the camera update loop.
const measureLabel = computed( () => {
    if ( !scene.value ) return;
    const context = document.createElement( 'canvas' ).getContext( '2d' );
    if ( !context ) return ( text ) => text.length * 8;
    const family = getComputedStyle( scene.value ).fontFamily;
    const widths = new Map();
    return ( text, weight ) => {
        const key = weight + ':' + text;
        if ( !widths.has( key ) ) {
            context.font = `${weight} 12px ${family}`;
            widths.set( key, context.measureText( text ).width );
        }
        return widths.get( key );
    };
} );
const labels = computed( () => {
    if ( !measureLabel.value ) return { papers: [], areas: [] };
    const { start, end } = drawing.value;
    const obstacles = [
        {
            left: start.x - ( yearLabelX.value < 0 ? yearLabelWidth.value : 5 ),
            right: start.x + ( yearLabelX.value > 0 ? yearLabelWidth.value : 5 ),
            top: end.y - 28,
            bottom: start.y + 10,
        },
    ];
    if ( panelBounds.value ) obstacles.push( panelBounds.value );
    if ( previewBox.value ) obstacles.push( previewBox.value );
    return spaceLabels( drawing.value, {
        width: width.value,
        height: height.value,
        activeId: activeId.value,
        tracedId: tracedPaperId.value,
        chosen: props.draft,
        subgraph: props.subgraph,
        zoom: camera.zoom,
        obstacles,
        measure: measureLabel.value,
    } );
} );

function updatePanelBounds() {
    const element = panel.value;
    if ( !element || !scene.value ) {
        panelBounds.value = null;
        return;
    }
    const map = scene.value.getBoundingClientRect();
    const box = element.getBoundingClientRect();
    panelBounds.value = {
        left: box.left - map.left,
        right: box.right - map.left,
        top: box.top - map.top,
        bottom: box.bottom - map.top,
    };
}

let observer;
let listeners;
function sizeScene( bounds ) {
    if (
        !bounds.width ||
        !bounds.height ||
        ( bounds.width === width.value && bounds.height === height.value )
    )
        return;
    width.value = bounds.width;
    height.value = bounds.height;
    updatePanelBounds();
    if ( keepFitted ) fitConnection();
    else if ( details.value ) revealMarker( selected.value );
}
onMounted( () => {
    listeners = new AbortController();
    // A pointer preview can be open while keyboard focus is outside the map.
    window.addEventListener( 'keydown', dismissPreview, { capture: true, signal: listeners.signal } );
    bindSpaceNavigation( scene.value, {
        panBy( dx, dy ) {
            const { nodes } = drawing.value;
            panBy(
                panDistance( nodes, 'x', width.value, dx ),
                panDistance( nodes, 'y', height.value, dy ),
            );
        },
        orbit,
        magnify,
        zoomAt,
        framePaper,
        resetView,
        signal: listeners.signal,
    } );
    bindMapTouch( scene.value, {
        dragBy: rotateDrag,
        onHold: holdPaper,
        panBy,
        zoomAt,
        signal: listeners.signal,
    } );
    sizeScene( scene.value.getBoundingClientRect() );
    observer = new ResizeObserver( ( [ entry ] ) => sizeScene( entry.contentRect ) );
    observer.observe( scene.value );
} );
onBeforeUnmount( () => {
    emit( 'save-camera', { ...camera }, props.subgraph );
    observer?.disconnect();
    listeners?.abort();
} );

// The evidence list can grow over a marker while the map itself stays the same size.
watch(
    panel,
    ( element, _, onCleanup ) => {
        updatePanelBounds();
        if ( !element ) return;
        let bounds = element.getBoundingClientRect();
        const panelObserver = new ResizeObserver( () => {
            const next = element.getBoundingClientRect();
            if ( !next.width || !next.height ) return;
            if ( next.width !== bounds.width || next.height !== bounds.height ) {
                updatePanelBounds();
                if ( keepFitted ) fitConnection();
                else if ( details.value ) revealMarker( selected.value, next );
            }
            bounds = next;
        } );
        panelObserver.observe( element );
        onCleanup( () => panelObserver.disconnect() );
    },
    { flush: 'post' },
);

// Resizing a preview must never reposition the selected marker or a fitted connection.
watch(
    preview,
    ( element, _, onCleanup ) => {
        previewSize.value = element?.getBoundingClientRect();
        if ( !element ) return;
        const size = new ResizeObserver( () => {
            previewSize.value = element.getBoundingClientRect();
        } );
        size.observe( element );
        onCleanup( () => size.disconnect() );
    },
    { flush: 'post' },
);

function orbit( horizontal, vertical ) {
    keepFitted = false;
    const anchor = camera.zoom > 1 && drawing.value.byId.get( selected.value || focused.value );
    camera.yaw += horizontal;
    camera.pitch = Math.max( -1.4, Math.min( 1.4, camera.pitch + vertical ) );
    if ( anchor ) {
        const next = drawing.value.byId.get( anchor.paper.id );
        panBy( anchor.x - next.x, anchor.y - next.y );
    }
}
function rotateDrag( dx, dy ) {
    orbit( dx * 0.009, dy * 0.009 );
}
function panBy( dx, dy ) {
    keepFitted = false;
    camera.centerX += dx / width.value;
    camera.centerY += dy / height.value;
}
function zoomAt( factor, x, y ) {
    const minimum = Math.min( 0.5, camera.zoom );
    const next = Math.max( minimum, Math.min( 8, camera.zoom * factor ) );
    if ( next === camera.zoom ) return;
    const ratio = next / camera.zoom;
    // Scale the map around the focus point in screen coordinates.
    panBy(
        ( width.value * camera.centerX - x ) * ( ratio - 1 ),
        ( height.value * camera.centerY - y ) * ( ratio - 1 ),
    );
    camera.zoom = next;
}
function centerOn( node ) {
    panBy( width.value / 2 - node.x, height.value / 2 - node.y );
}
function dismissPreview( event ) {
    if ( event.key !== 'Escape' || !previewNode.value || event.target.closest?.( 'dialog' ) ) return;
    event.stopPropagation();
    event.preventDefault();
    held.value = null;
    hovered.value = null;
    focusPreviewDismissed.value = true;
}
function holdPaper( target ) {
    const id = target.closest( '[data-space-paper]' )?.dataset.spacePaper;
    if ( !( selectedPaper.value || props.draft ) || !id || id === selected.value ) return;
    held.value = id;
    return () => {
        held.value = null;
    };
}
function hoverPaper( id, event ) {
    if ( event.pointerType === 'touch' || drag ) return;
    hovered.value = id;
}
function focusPaper( node, event ) {
    if ( drag ) return;
    hovered.value = null;
    focused.value = node.paper.id;
    focusPreviewDismissed.value = false;
    if ( !event.currentTarget.matches( ':focus-visible' ) ) return;
    if ( selected.value && details.value ) return revealMarker( node.paper.id );
    // Keep papers reached with Tab visible in a zoomed or panned view.
    if ( node.x < 12 || node.x > width.value - 12 || node.y < 12 || node.y > height.value - 12 )
        centerOn( node );
}
function magnify( factor ) {
    const id = selected.value || focused.value || hovered.value;
    const node = drawing.value.byId.get( id );
    if ( node && node.x >= 0 && node.x <= width.value && node.y >= 0 && node.y <= height.value )
        zoomAt( factor, node.x, node.y );
    else zoomAt( factor, width.value / 2, height.value / 2 );
}
function framePaper() {
    const node = activeNode.value;
    if ( !node ) return;
    const id = node.paper.id;
    hovered.value = null;
    if ( camera.zoom < 2.5 ) zoomAt( 2.5 / camera.zoom, node.x, node.y );
    if ( panel.value ) frameInMap( id, panel.value.getBoundingClientRect() );
    else {
        centerOn( node );
        focusMarker( id );
    }
}
function clearFit() {
    beforeFit.value = null;
    keepFitted = false;
}
watch( pinnedLink, clearFit );

function fitConnection() {
    const line = drawing.value.links.find( ( entry ) => entry.link.id === pinnedLink.value );
    if ( !line || !panelBounds.value ) return;
    const { from, to } = line;
    const frame = connectionFrame(
        from,
        to,
        width.value,
        height.value,
        panelBounds.value,
        camera.zoom,
    );
    if ( !frame ) return;
    beforeFit.value ??= { ...camera };
    // Scale around the line's midpoint, then place it in the free part of the map.
    const dx = camera.centerX * width.value - ( from.x + to.x ) / 2;
    const dy = camera.centerY * height.value - ( from.y + to.y ) / 2;
    camera.centerX = ( frame.x + dx * frame.scale ) / width.value;
    camera.centerY = ( frame.y + dy * frame.scale ) / height.value;
    camera.zoom *= frame.scale;
    keepFitted = true;
}

function toggleConnectionFit() {
    if ( !beforeFit.value ) return fitConnection();
    Object.assign( camera, beforeFit.value );
    clearFit();
}

function resetView() {
    clearFit();
    Object.assign( camera, defaultCamera );
}
let drag;
let dragged = false;
function startDrag( event ) {
    if ( event.button !== 0 || drag ) return;
    dragged = false;
    if ( event.pointerType === 'touch' ) {
        hovered.value = null;
        return;
    }
    drag = { id: event.pointerId, x: event.clientX, y: event.clientY, pan: event.shiftKey };
}
function moveDrag( event ) {
    if ( drag?.id !== event.pointerId ) return;
    const dx = event.clientX - drag.x;
    const dy = event.clientY - drag.y;
    if ( !dragged && Math.hypot( dx, dy ) < 4 ) return;
    if ( !dragged ) scene.value.setPointerCapture( event.pointerId );
    dragged = true;
    hovered.value = null;
    if ( drag.pan ) panBy( dx, dy );
    else rotateDrag( dx, dy );
    drag.x = event.clientX;
    drag.y = event.clientY;
}
function stopDrag( event ) {
    if ( drag?.id === event.pointerId ) drag = null;
}
function inspectPaper( id, event ) {
    if ( dragged && event.detail ) {
        event.preventDefault();
        return;
    }
    if ( event.ctrlKey || event.metaKey || event.shiftKey || event.altKey ) return;
    event.preventDefault();
    if ( props.draft ) {
        // A tap also focuses the marker. Keep the next target clear after the tap.
        if ( event.detail ) {
            focusPreviewDismissed.value = true;
            hovered.value = null;
        }
        return emit( 'toggle-paper', id );
    }
    if ( selected.value === id ) return closeDetails();
    return selectPaper( id );
}
function startSelection() {
    const pinned = selectedLinks.value.find( ( link ) => link.id === pinnedLink.value );
    const initial = pinned ? [ pinned.from, pinned.to ] : selected.value ? [ selected.value ] : [];
    clearFit();
    selected.value = null;
    trail.value = [];
    hovered.value = null;
    emit( 'start-selection', initial );
}
function selectPaper( id ) {
    trail.value = [];
    return showPaperDetails( id, revealMarker );
}
function followPaper( id, linkId ) {
    if ( id === selected.value || !neighbors.value.has( id ) ) return;
    trail.value.push( {
        id: selected.value,
        linkId,
        camera: { ...camera },
    } );
    return showPaperDetails( id );
}
async function showPaperDetails( id, positionMarker = frameInMap ) {
    selected.value = id;
    await nextTick();
    if ( selected.value !== id || !details.value ) return;
    positionMarker( id, details.value.$el.getBoundingClientRect() );
    details.value.focus();
}
function revealMarker( id, panel = details.value?.$el.getBoundingClientRect() ) {
    const node = drawing.value.byId.get( id );
    if ( !node || !scene.value || !panel ) return;
    const map = scene.value.getBoundingClientRect();
    if ( !map.width || !map.height ) return;
    const point = { x: map.left + node.x, y: map.top + node.y };
    const target = visibleMarkerPosition( point, map, panel );
    if ( target.x !== point.x || target.y !== point.y ) panBy( target.x - point.x, target.y - point.y );
}
function frameInMap( id, panel ) {
    const node = drawing.value.byId.get( id );
    if ( !node || !scene.value ) return;
    const map = scene.value.getBoundingClientRect();
    // Place the marker in the larger free area beside or above the inspector.
    const freeWidth = Math.max( 0, Math.min( map.width, panel.left - map.left ) );
    const freeHeight = Math.max( 0, Math.min( map.height, panel.top - map.top ) );
    const beside = freeWidth * map.height >= map.width * freeHeight;
    const x = ( beside ? freeWidth : map.width ) / 2;
    const y = ( beside ? map.height : freeHeight ) / 2;
    panBy( x - node.x, y - node.y );
}
async function backToPaper() {
    const previous = trail.value.pop();
    if ( !previous ) return;
    selected.value = previous.id;
    Object.assign( camera, previous.camera );
    await nextTick();
    if ( selected.value === previous.id ) details.value?.focus( previous.linkId );
}
function focusMarker( id ) {
    scene.value
        ?.querySelector( `[data-space-paper="${CSS.escape( id )}"]` )
        ?.focus( { preventScroll: true } );
}
function closeDetails() {
    if ( !selected.value ) return;
    const id = selected.value;
    selected.value = null;
    trail.value = [];
    hovered.value = null;
    focusMarker( id );
    focusPreviewDismissed.value = true;
}
function matchLabel( id ) {
    const count = props.matchCounts.get( id ) || 0;
    return count === 1 ? '1 matching result' : count + ' matching results';
}
watch(
    () => props.locateRequest,
    async ( request ) => {
        if ( !request || !papersById.value.has( request.id ) ) return;
        trail.value = [];
        hovered.value = null;
        if ( request.inspect ) return showPaperDetails( request.id );
        selected.value = null;
        await nextTick();
        const node = drawing.value.byId.get( request.id );
        if ( !node ) return;
        centerOn( node );
        await nextTick();
        focusMarker( request.id );
    },
    { immediate: true },
);
</script>

<template>
    <section
        class="paper-space"
        :class="{ 'in-subgraph': subgraph }"
        aria-label="3D paper map"
        @keydown.esc="draft ? emit( 'cancel-selection' ) : closeDetails()"
    >
        <svg
            ref="scene"
            class="space-scene"
            :class="{
                tracing: tracedRow,
                comparing: !tracedRow && previewLinks.length,
                inspecting: selectedPaper || draft,
            }"
            :viewBox="`0 0 ${width} ${height}`"
            tabindex="0"
            role="group"
            aria-label="Papers and connections in 3D"
            aria-describedby="space-description"
            @pointerdown="startDrag"
            @pointermove="moveDrag"
            @pointerup="stopDrag"
            @pointercancel="stopDrag"
            @lostpointercapture.self="stopDrag"
            @pointerleave="!dragged && stopDrag( $event )"
            @dragstart.prevent
        >
            <defs>
                <clipPath id="space-hit-area">
                    <circle :r="hitRadius" />
                </clipPath>
                <marker
                    id="space-direction"
                    markerUnits="userSpaceOnUse"
                    markerWidth="8"
                    markerHeight="8"
                    refX="16"
                    refY="4"
                    orient="auto"
                    viewBox="0 0 8 8"
                >
                    <path d="M0 0 L8 4 L0 8 Z" fill="context-stroke" />
                </marker>
            </defs>
            <g aria-hidden="true">
                <g
                    v-for="plate in drawing.plates"
                    :key="plate.name"
                    :data-tone="tones.get( plate.name )"
                >
                    <polygon class="plate" :points="plate.points" />
                </g>
                <line
                    v-for="node in drawing.nodes"
                    :key="node.paper.id"
                    class="stem"
                    :x1="node.foot.x"
                    :y1="node.foot.y"
                    :x2="node.x"
                    :y2="node.y"
                />
                <line
                    v-for="{ link, from, to } in drawing.links"
                    :key="link.id"
                    :data-space-link="link.id"
                    :transform="separateLink( link, from, to )"
                    :class="{
                        traced: tracedRow?.link.id === link.id,
                        compared: previewLinks.includes( link ),
                    }"
                    :x1="from.x"
                    :y1="from.y"
                    :x2="to.x"
                    :y2="to.y"
                    :stroke="relationTypes[ link.type ].color"
                    :marker-end="showArrow( link ) ? 'url(#space-direction)' : undefined"
                    :opacity="lineOpacity( link )"
                    :stroke-width="draftLinks?.has( link.id ) ? 2 : subgraph ? 1.6 : 1"
                />
                <g
                    v-if="papers.length && yearTicks.length"
                    class="year-axis"
                    :class="{ 'labels-right': yearLabelX > 0 }"
                    :transform="`translate(${drawing.start.x} 0)`"
                >
                    <line x1="0" x2="0" :y1="drawing.start.y" :y2="drawing.end.y" />
                    <text v-if="drawing.end.y >= 26" :x="yearLabelX" :y="drawing.end.y - 13">
                        Year
                    </text>
                    <g
                        v-for="tick in yearTicks"
                        :key="tick.year"
                        class="year-tick"
                        :data-year="tick.year"
                        :class="{ active: tick.year === activePaper?.year }"
                        :transform="`translate(0 ${tick.y})`"
                    >
                        <line x1="-4" x2="4" y1="0" y2="0" />
                        <text :x="yearLabelX" y="4">{{ tick.label }}</text>
                    </g>
                </g>
            </g>
            <g aria-hidden="true" class="map-labels">
                <text
                    v-for="plate in labels.areas"
                    :key="plate.name"
                    class="plate-name"
                    :data-tone="tones.get( plate.name )"
                    :x="plate.center.x"
                    :y="plate.center.y + 4"
                >
                    {{ plate.name }}
                </text>
                <g
                    v-for="label in labels.papers"
                    :key="label.node.paper.id"
                    :data-tone="tones.get( paperGroupName( label.node.paper ) )"
                >
                    <line
                        v-if="label.leader"
                        class="label-leader"
                        :x1="label.node.x"
                        :y1="label.node.y"
                        :x2="label.leaderX"
                        :y2="label.y"
                    />
                    <text class="point-label" :x="label.x" :y="label.y + 4">
                        {{ label.text }}
                    </text>
                </g>
            </g>
            <a
                v-for="node in drawing.nodes"
                :key="node.paper.id"
                :href="paperHref( node.paper.id )"
                :data-space-paper="node.paper.id"
                role="button"
                :aria-pressed="draft?.has( node.paper.id )"
                :aria-expanded="draft ? undefined : selected === node.paper.id"
                :aria-controls="selected === node.paper.id ? 'space-paper-details' : undefined"
                :aria-describedby="previewNode === node ? 'space-paper-preview' : undefined"
                :data-tone="tones.get( paperGroupName( node.paper ) )"
                :class="{
                    traced: node.paper.id === tracedPaperId,
                    unrelated:
                        selected &&
                        previewNode !== node &&
                        node.paper.id !== selected &&
                        ( tracedRow
                            ? node.paper.id !== tracedPaperId
                            : !neighbors.has( node.paper.id ) ),
                }"
                :transform="`translate(${node.x} ${node.y})`"
                :aria-label="`${node.paper.title}, ${node.paper.year}${matchCounts ? ', ' + matchLabel( node.paper.id ) : ''}`"
                @focus="focusPaper( node, $event )"
                @blur="focused = null"
                @pointerenter="hoverPaper( node.paper.id, $event )"
                @pointerleave="hovered = null"
                @contextmenu="held && $event.preventDefault()"
                @click="inspectPaper( node.paper.id, $event )"
                @keydown.space.prevent
                @keyup.space="inspectPaper( node.paper.id, $event )"
            >
                <polygon
                    v-if="node.target.points"
                    :points="node.target.points"
                    clip-path="url(#space-hit-area)"
                    fill="transparent"
                />
                <circle v-else :r="hitRadius" fill="transparent" />
                <rect
                    v-if="matchCounts?.has( node.paper.id )"
                    x="-9"
                    y="-9"
                    width="18"
                    height="18"
                    class="match"
                />
                <circle
                    class="point"
                    :class="{ core: node.paper.tier === 'core' }"
                    :r="node.paper.tier === 'core' ? 7 : 5"
                />
                <circle
                    v-if="node.paper.id === tracedPaperId"
                    class="trace-ring"
                    r="11"
                    fill="none"
                    :stroke="relationTypes[ tracedRow.link.type ].color"
                    stroke-width="2.5"
                />
            </a>
            <!-- Keep checkmarks above overlapping markers without changing their hit areas. -->
            <g
                v-for="node in pickedNodes"
                :key="node.paper.id"
                class="picked"
                aria-hidden="true"
                :transform="`translate(${node.x} ${node.y})`"
            >
                <circle r="9" />
                <path d="M-4 0 L-1 3 L4 -3" />
            </g>
            <circle
                v-if="selectedPaper && activeNode.target.nearby.length"
                class="preview-ring"
                aria-hidden="true"
                :data-tone="tones.get( paperGroupName( activePaper ) )"
                :cx="activeNode.x"
                :cy="activeNode.y"
                r="11"
            />
            <circle
                v-if="previewNode && previewPaper.id !== tracedPaperId"
                class="preview-ring"
                aria-hidden="true"
                :data-tone="tones.get( paperGroupName( previewPaper ) )"
                :cx="previewNode.x"
                :cy="previewNode.y"
                r="11"
            />
        </svg>
        <SpacePaperDetails
            v-if="selectedPaper"
            :key="selectedPaper.id"
            ref="details"
            :paper="selectedPaper"
            :nearby="activeNode.target.nearby"
            :previous-paper="previousPaper"
            :papers="papersById"
            :connections="selectedLinks"
            :match-count="matchCounts && ( matchCounts.get( selectedPaper.id ) || 0 )"
            :tone="tones.get( paperGroupName( selectedPaper ) )"
            @open-paper="( id, layer, trigger ) => emit( 'open-paper', id, layer, trigger )"
            @open-connection="( link, trigger ) => emit( 'open-connection', link, trigger )"
            @show-in-2d="emit( 'show-in-2d', $event )"
            @frame="framePaper"
            @select-nearby="selectPaper"
            @follow="followPaper"
            @back="backToPaper"
            @close="closeDetails"
        />
        <div
            v-if="previewNode"
            id="space-paper-preview"
            ref="preview"
            class="space-detail"
            :class="{
                compact: compactPreview,
                minimal: previewHeight < 210,
                tiny: previewHeight < 50,
            }"
            :style="previewStyle"
            :data-tone="tones.get( paperGroupName( previewPaper ) )"
            role="tooltip"
        >
            <strong v-if="previewHeight < 80">
                {{ previewPaper.id }} · {{ previewPaper.year }} ·
                {{ previewPaper.mapLabel || previewPaper.shortTitle }}
            </strong>
            <template v-else>
                <span class="preview-meta">
                    {{ previewPaper.id }} · {{ previewPaper.year }} ·
                    {{ paperGroupName( previewPaper ) }}
                    <template v-if="matchCounts">· {{ matchLabel( previewPaper.id ) }}</template>
                </span>
                <strong>{{ compactPreview ? previewPaper.shortTitle : previewPaper.title }}</strong>
                <SpacePaperSummary v-if="previewHeight >= 125" :paper="previewPaper" />
            </template>
            <span v-if="previewRelation" class="preview-relation">{{ previewRelation }}</span>
        </div>
        <SpaceSelectionBar
            v-if="draft || subgraph"
            :choosing="!!draft"
            :count="draft?.size ?? papers.length"
            :links="draftLinks?.size ?? connections.length"
            @browse="emit( 'browse-papers' )"
            @clear="emit( 'clear-selection' )"
            @cancel="emit( 'cancel-selection' )"
            @apply="emit( 'view-subgraph', { yaw: camera.yaw, pitch: camera.pitch } )"
            @edit="startSelection"
            @restore="emit( 'full-map' )"
        />
        <p id="space-description" class="sr-only">
            <template v-if="draft">
                Select two or more markers or choose papers from the list. Select View subgraph to
                isolate them.
            </template>
            <template v-else-if="subgraph">
                Only the selected papers and their connections are visible. Select Full map to
                return.
            </template>
            Press Tab to preview a paper. Open Help for the 3D controls.
        </p>
        <div
            class="network-controls space-controls"
            :class="{ 'has-trace': pinnedLink }"
            role="group"
            aria-label="3D camera"
        >
            <button
                type="button"
                aria-label="Zoom out"
                :disabled="camera.zoom <= 0.5"
                @click="magnify( 1 / 1.25 )"
            >
                −
            </button>
            <button
                type="button"
                aria-label="Zoom in"
                :disabled="camera.zoom >= 8"
                @click="magnify( 1.25 )"
            >
                +
            </button>
            <output class="space-zoom" aria-label="Zoom level" aria-live="off">
                {{ Math.round( camera.zoom * 100 ) }}%
            </output>
            <button type="button" aria-label="Reset view" @click="resetView">
                <span class="reset-word">Reset</span>
                <span class="reset-icon" aria-hidden="true">↺</span>
                <span class="reset-suffix">view</span>
            </button>
            <SelectPapersButton
                v-if="!draft && !subgraph && papers.length > 1"
                @click="startSelection"
            />
            <button
                v-if="pinnedLink"
                type="button"
                class="fit-connection"
                :aria-label="beforeFit ? 'Restore view' : 'Fit connection'"
                @click="toggleConnectionFit"
            >
                <template v-if="beforeFit">
                    <span class="restore-word">Restore</span>
                    <span class="restore-icon" aria-hidden="true">↶</span>
                    <span class="fit-suffix">view</span>
                </template>
                <template v-else>
                    Fit
                    <span class="fit-suffix">connection</span>
                </template>
            </button>
        </div>
    </section>
</template>

<style scoped>
.paper-space {
    --scene-top: max(68px, calc(env(safe-area-inset-top) + 64px));
    position: absolute;
    inset: 0;
    display: flex;
    flex-direction: column;
    padding: var(--scene-top) 0 max(70px, calc(env(safe-area-inset-bottom) + 56px));
    background: #fff;
}
.space-scene {
    flex: 1;
    width: 100%;
    min-height: 0;
    touch-action: none;
    -webkit-tap-highlight-color: transparent;
    user-select: none;
    cursor: grab;
}
/* Show keyboard focus on the camera controls instead of outlining the whole map. */
.space-scene:focus {
    outline: none;
}
.space-scene:focus-visible ~ .space-controls {
    outline: 2px solid var(--focus);
    outline-offset: 2px;
}
.space-scene:active {
    cursor: grabbing;
}
.space-scene.inspecting a {
    -webkit-touch-callout: none;
}
.plate {
    fill: var(--area-wash);
    stroke: var(--area-accent);
    stroke-opacity: 0.65;
}
.stem {
    stroke: #8a9990;
    stroke-dasharray: 2 4;
    opacity: 0.5;
}
.comparing [data-space-link] {
    opacity: 0.12;
}
.tracing [data-space-link] {
    opacity: 0.045;
}
.comparing [data-space-link].compared,
.tracing [data-space-link].traced {
    opacity: 1;
    stroke-width: 2.5;
}
.point,
.match,
.picked,
.trace-ring {
    pointer-events: none;
}
.picked circle {
    fill: var(--green);
    stroke: white;
    stroke-width: 2;
}
.picked path {
    fill: none;
    stroke: white;
    stroke-width: 2;
    stroke-linecap: round;
    stroke-linejoin: round;
}
.preview-ring {
    pointer-events: none;
    fill: none;
    stroke: var(--area-ink);
    stroke-width: 1.5;
}
.year-axis line {
    stroke: #78857e;
}
.plate-name,
.year-axis text,
.point-label {
    font-size: 12px;
    paint-order: stroke;
    stroke: white;
    stroke-width: 3px;
    stroke-linejoin: round;
    pointer-events: none;
}
.year-axis text {
    text-anchor: end;
    fill: var(--atlas-muted);
}
.year-axis.labels-right text {
    text-anchor: start;
}
.year-tick.active text {
    fill: var(--atlas-ink);
    font-weight: 700;
}
.year-tick.active line {
    stroke: var(--atlas-ink);
    stroke-width: 3;
}
.map-labels {
    pointer-events: none;
    text-anchor: middle;
}
.label-leader {
    stroke: var(--area-ink);
}
.map-labels text {
    fill: var(--area-ink);
}
.point-label {
    font-weight: 600;
}
.point {
    fill: var(--area-accent);
    stroke: var(--area-ink);
    stroke-width: 1.5;
}
.point.core {
    stroke-width: 3;
}
.match {
    fill: white;
    stroke: var(--green);
    stroke-width: 2;
}
.space-scene a {
    cursor: pointer;
}
.space-scene a.unrelated:not(:hover, :focus-visible) {
    opacity: 0.35;
}
.space-scene a[aria-expanded='true'] .point {
    stroke: var(--atlas-ink);
    stroke-width: 4;
}
.space-scene a:focus-visible .point,
.space-scene a:hover .point {
    stroke: var(--atlas-ink);
    stroke-width: 3;
}
.space-zoom {
    min-width: 4.5em;
    text-align: center;
    color: var(--green);
    font-size: 13px;
    font-variant-numeric: tabular-nums;
}
@media (max-width: 670px) {
    .space-zoom {
        display: none;
    }
}
.space-detail {
    position: absolute;
    top: var(--scene-top);
    left: 0;
    width: min(360px, calc(100% - 24px));
    padding: 12px 14px;
    border: 1px solid var(--line);
    border-left: 4px solid var(--area-accent);
    border-radius: 10px;
    background: white;
    box-shadow: 0 3px 16px #203b3024;
    overflow: hidden;
    overflow-wrap: anywhere;
    pointer-events: none;
}
.preview-meta,
.preview-relation {
    display: block;
    margin-bottom: 5px;
    color: var(--area-ink);
    font-size: 13px;
    line-height: 1.3;
}
.preview-relation {
    border-top: 1px solid var(--line);
    margin: 7px 0 0;
    padding-top: 5px;
    font-weight: 600;
}
.space-detail strong {
    display: block;
    color: var(--atlas-ink);
    text-wrap: balance;
    font:
        600 16px/1.25 Georgia,
        serif;
}
.space-detail.compact {
    padding: 8px 12px;
}
.space-detail.compact strong {
    font-size: 14px;
}
.space-detail.minimal :deep(.space-finding) {
    display: none;
}
.space-detail.tiny {
    padding-block: 4px;
}
.space-detail.tiny .preview-relation {
    border: 0;
    padding: 0;
    margin-top: 2px;
    font-size: 12px;
}
.space-controls {
    left: max(14px, env(safe-area-inset-left));
    right: auto;
}
.space-controls button:first-child,
.space-controls button:nth-child(2) {
    font-size: 20px;
}
.reset-icon,
.restore-icon {
    display: none;
}
.reset-suffix,
.restore-icon + .fit-suffix {
    margin-left: 0.25em;
}
.in-subgraph .space-paper-details {
    max-height: min(58%, calc(100% - 202px));
}
.space-controls .fit-connection {
    color: var(--green);
    font-weight: 600;
    border-left: 1px solid var(--line);
}
@media (max-width: 600px) {
    .in-subgraph .space-paper-details {
        bottom: calc(128px + env(safe-area-inset-bottom));
        max-height: min(42%, calc(100% - 240px));
    }
    .has-trace .start-selection :deep(span),
    .has-trace .reset-suffix {
        display: none;
    }
}
@media (max-width: 450px) {
    .space-controls button {
        padding-inline: 5px;
    }
    .reset-suffix,
    .space-controls .fit-suffix {
        display: none;
    }
}
@media (max-width: 365px) {
    .reset-word,
    .has-trace .fit-connection .restore-word {
        display: none;
    }
    .reset-icon,
    .restore-icon {
        display: inline;
        font-size: 18px;
    }
    .space-controls {
        left: max(6px, env(safe-area-inset-left));
    }
}
</style>
