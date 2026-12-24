<script setup>
import { computed, onMounted, onBeforeUnmount, shallowReactive, watch } from 'vue';
import '../vendor/autoform/project-map-layout.js';
import '../vendor/autoform/project-map-local.js';
import { mapLayout, dependencyLayout, tieredLayout, edgeLabels } from '../graph-adapter.js';
import { rich } from '../reading.js';
import { importanceText, paperText, relationWidth } from '../paper-relations.js';
import {
    edgeTitle,
    itemInspector,
    workflowLabels,
    mapResultIndex,
    mapVerdict,
} from '../item-inspector.js';
import { resultMarks, marks } from '../verification.js';
import LeanStep from '../components/LeanStep.vue';

const { data, items } = defineProps( { data: Object, items: Map } );
const papers = new Map( data.papers.map( ( paper ) => [ paper.id, paper ] ) );
const results = mapResultIndex( data );
const emit = defineEmits( [ 'open-paper', 'open-connection' ] );
const byId = ( id ) => document.getElementById( id );
const state = shallowReactive( {
    data,
    selected: data.papers[ 0 ].id,
    tab: 'source',
    view: 'dependency',
    query: '',
    kind: 'all',
    tier: 'all',
    cluster: 'all',
    edgeKind: 'cites',
    focus: null,
    neighborhood: false,
    edgeId: null,
    pose: null,
    bounds: null,
    dragged: false,
} );
const clusters = new Set( data.papers.map( ( paper ) => paper.cluster ) );
const coreCount = data.papers.filter( ( paper ) => paper.tier === 'core' ).length;
const paperCounts = `${coreCount} core · ${data.papers.length - coreCount} related`;
const directions = {
    uses: 'Paper using the result → source',
    cites: 'Citing paper → cited paper',
    propagates_issue: 'Affected result → upstream issue',
    repairs: 'Revised version → original version',
};
const tabs = { source: '01 Source and assumptions', review: '02 Review', evidence: '03 Evidence' };
const inspector = computed( () =>
    itemInspector( {
        data,
        items,
        papers,
        results,
        selected: state.selected,
        edgeId: state.edgeId,
        tab: state.tab,
    } ),
);

function resetFilters() {
    Object.assign( state, { tier: 'all', cluster: 'all', neighborhood: false, focus: null } );
}

function changeTab( event ) {
    if ( ![ 'ArrowLeft', 'ArrowRight', 'Home', 'End' ].includes( event.key ) ) return;
    event.preventDefault();
    const names = Object.keys( tabs );
    let index =
        ( names.indexOf( state.tab ) + ( event.key === 'ArrowRight' ? 1 : -1 ) + names.length ) %
        names.length;
    if ( event.key === 'Home' ) index = 0;
    if ( event.key === 'End' ) index = names.length - 1;
    state.tab = names[ index ];
    byId( 'tab-' + state.tab ).focus();
}

function paperFor( item ) {
    return item.kind === 'paper' ? item : items.get( item.paperId );
}

function matches( item ) {
    const q = state.query.trim().toLowerCase();
    return (
        ( state.kind === 'all' || state.kind === item.kind ) &&
        ( !q || ( item.kind !== 'paper' && item.title.toLowerCase().includes( q ) ) )
    );
}

function select( id ) {
    if ( state.focus && paperFor( items.get( id ) ).id !== state.focus ) state.focus = null;
    state.edgeId = null;
    state.selected = id;
    history.replaceState( null, '', '#' + encodeURIComponent( id ) );
}

const tree = computed( () => {
    const groups = [];
    for ( const paper of data.papers ) {
        if ( state.tier !== 'all' && paper.tier !== state.tier ) continue;
        if ( state.cluster !== 'all' && paper.cluster !== state.cluster ) continue;
        const expanded =
            state.selected === paper.id ||
            items.get( state.selected )?.paperId === paper.id ||
            state.query ||
            state.kind !== 'all';
        const children = expanded
            ? [ ...items.values() ].filter( ( item ) => item.paperId === paper.id && matches( item ) )
            : [];
        if ( matches( items.get( paper.id ) ) || children.length ) groups.push( { paper, children } );
    }
    return groups;
} );
const searchStatus = computed( () => {
    if ( !state.query && state.kind === 'all' ) return '';
    const count = tree.value.reduce(
        ( sum, { paper, children } ) => sum + Number( matches( items.get( paper.id ) ) ) + children.length,
        0,
    );
    return count
        ? `${count} matching ${count === 1 ? 'item' : 'items'}`
        : 'No matches. Try another task or claim title.';
} );

function svg( tag, attrs = {} ) {
    const el = document.createElementNS( 'http://www.w3.org/2000/svg', tag );
    for ( const [ k, v ] of Object.entries( attrs ) ) el.setAttribute( k, String( v ) );
    return el;
}

function wrapped( value, width, fontSize ) {
    const lines = [];
    let current = '';
    let used = 0;
    for ( const char of value ) {
        const weight = /[\u0000-\u00ff]/.test( char ) ? fontSize * 0.55 : fontSize;
        if ( used + weight > width && current ) {
            lines.push( current );
            current = '';
            used = 0;
        }
        current += char;
        used += weight;
    }
    if ( current ) lines.push( current );
    return lines;
}

function addText( parent, value, x, y, width, size, klass, maxLines = 2 ) {
    // Packed nodes can be narrower than the label padding on a small screen.
    if ( width < size ) return;
    if ( klass === 'node-title' && parent.classList.contains( 'claim' ) ) {
        // A foreignObject allows an SVG node label to contain accessible HTML math.
        const box = svg( 'foreignObject', { x, y: y - size, width, height: size * 1.45 * maxLines } );
        const label = document.createElement( 'div' );
        label.className = 'claim-map-title';
        label.id = 'map-title-' + parent.dataset.node;
        parent.setAttribute( 'aria-labelledby', label.id );
        label.style.webkitLineClamp = String( maxLines );
        label.innerHTML = rich( value );
        box.append( label );
        parent.append( box );
        return;
    }
    const text = svg( 'text', { x, y, class: klass, 'font-size': size } );
    const lines = wrapped( value, width, size );
    lines.slice( 0, maxLines ).forEach( ( line, i ) => {
        const t = svg( 'tspan', { x, dy: i ? size * 1.45 : 0 } );
        t.textContent = line + ( i === maxLines - 1 && lines.length > maxLines ? '…' : '' );
        text.append( t );
    } );
    parent.append( text );
}

function setPose( pose ) {
    state.pose = pose;
    byId( 'map' ).setAttribute( 'viewBox', [ pose.x, pose.y, pose.w, pose.h ].join( ' ' ) );
}

function resetPose() {
    if ( !state.bounds ) return;
    const b = state.bounds;
    const stage = mapStage();
    const camera = globalThis.AutoformMapLayout.fitCamera(
        { x: b.x - 12, y: b.y - 12, w: b.w + 24, h: b.h + 24 },
        stage,
    );
    setPose( { x: camera.x, y: camera.y, w: stage.w / camera.z, h: stage.h / camera.z } );
}

function mapStage() {
    const { width, height } = byId( 'stage' ).getBoundingClientRect();
    return { w: width || 820, h: height || 580 };
}

function currentLayout( item, paper, stage ) {
    if ( state.view === 'atlas' ) return mapLayout( state.data, state.focus, stage );
    if ( state.edgeKind === 'cites' )
        return tieredLayout( state.data, {
            tier: state.tier,
            cluster: state.cluster,
            focus: state.neighborhood ? paper.id : null,
        } );
    const focus =
        item.kind === 'claim'
            ? item.id
            : state.data.claims.find( ( claim ) => claim.paperId === paper.id )?.id;
    return dependencyLayout( state.data, focus, state.edgeKind );
}

function showEdge( id ) {
    if ( data.edges.some( ( edge ) => edge.id === id && edge.kind === 'cites' ) ) {
        emit( 'open-connection', id );
        return;
    }
    state.edgeId = id;
    state.tab = 'review';
}

function edgeRoute( edge, source, target ) {
    if ( edge.points?.length ) {
        const points = [];
        for ( let index = 0; index < edge.points.length; index += 2 ) {
            points.push( `${edge.points[ index ]},${edge.points[ index + 1 ]}` );
        }
        return 'M' + points.join( ' L' );
    }
    const right = target.x > source.x;
    const x1 = source.x + ( right ? source.w : 0 );
    const x2 = target.x + ( right ? 0 : target.w );
    const y1 = source.y + source.h / 2;
    const y2 = target.y + target.h / 2;
    const mid = ( x1 + x2 ) / 2;
    return `M${x1},${y1} C${mid},${y1} ${mid},${y2} ${x2},${y2}`;
}

function mapEdge( edge, boxes, paper ) {
    const label = edgeLabels[ edge.kind ];
    const endpoints = edgeTitle( edge, items );
    const description = `${label} · ${endpoints} · ${importanceText( edge )}`;
    const connected = edge.from === paper.id || edge.to === paper.id;
    const line = svg( 'path', {
        d: edgeRoute( edge, boxes.get( edge.from ), boxes.get( edge.to ) ),
        class: `edge ${edge.kind}${connected ? ' connected' : ''}`,
        'stroke-width': relationWidth( edge ),
        'marker-end': 'url(#arrow)',
        role: 'button',
        tabindex: 0,
        'aria-label': description,
    } );
    const title = svg( 'title' );
    title.textContent = `${description} · ${paperText( edge.rationale, papers )}`;
    line.append( title );
    line.onclick = ( event ) => {
        event.stopPropagation();
        showEdge( edge.id );
    };
    line.onkeydown = ( event ) => {
        if ( event.key !== 'Enter' && event.key !== ' ' ) return;
        event.preventDefault();
        showEdge( edge.id );
    };
    return line;
}

function expandMapPaper( item ) {
    state.selected = item.id;
    state.edgeId = null;
    if ( state.view === 'atlas' ) state.focus = item.id;
    else state.neighborhood = true;
}

function mapNode( node ) {
    const item = items.get( node.id );
    const box = node.box;
    if ( !box || !item ) return null;
    const childMatch =
        item.kind === 'paper' &&
        [ ...items.values() ].some( ( t ) => t.paperId === item.id && matches( t ) );
    const dim = !matches( item ) && !childMatch;
    const classes = [ 'map-node', item.kind, item.tier ];
    if ( state.selected === node.id ) classes.push( 'selected' );
    if ( dim ) classes.push( 'dimmed' );
    const kind = { paper: 'Paper', task: 'Task', claim: 'Claim' }[ item.kind ];
    const group = svg( 'g', {
        class: classes.filter( Boolean ).join( ' ' ),
        tabindex: 0,
        role: 'button',
        'aria-label': `${kind}: ${item.shortTitle || item.title}`,
        'data-node': node.id,
    } );
    group.id = 'map-node-' + node.id;
    group.append( svg( 'rect', { x: box.x, y: box.y, width: box.w, height: box.h, rx: 6 } ) );
    const title = svg( 'title' );
    title.textContent =
        item.kind === 'claim' && /[\\$]/.test( item.title )
            ? [ paperFor( item ).shortTitle, item.number || item.claimKind || 'Claim' ].join( ' · ' )
            : item.title;
    group.append( title );
    if ( item.kind === 'paper' ) {
        addText( group, item.shortTitle, box.x + 13, box.y + 26, box.w - 26, 17, 'node-title', 1 );
        addText(
            group,
            `${item.year} · ${item.tier === 'core' ? 'Core' : 'Related'} · ${item.citationCount ?? '—'} citations`,
            box.x + 13,
            box.y + 43,
            box.w - 26,
            11,
            'node-meta',
            1,
        );
    } else {
        addText(
            group,
            item.kind === 'task'
                ? 'Task · ' + workflowLabels[ item.workflow ]
                : mapVerdict( item, results ),
            box.x + 13,
            box.y + 23,
            box.w - 26,
            11,
            'node-meta',
            1,
        );
        addText( group, item.title, box.x + 13, box.y + 49, box.w - 26, 15, 'node-title', 3 );
        if ( box.h > 120 )
            addText(
                group,
                item.kind === 'task' ? 'Research task' : 'v' + item.version,
                box.x + 13,
                box.y + box.h - 16,
                box.w - 26,
                10,
                'node-label',
                1,
            );
    }

    function openNode() {
        if ( item.kind === 'paper' ) emit( 'open-paper', item.id );
        else select( node.id );
    }
    group.onclick = ( event ) => {
        event.stopPropagation();
        if ( !state.dragged ) openNode();
    };
    group.onkeydown = ( event ) => {
        if ( event.key === 'Enter' || event.key === ' ' ) {
            event.preventDefault();
            openNode();
            byId( group.id )?.focus( { preventScroll: true } );
        } else if ( event.key === 'ArrowRight' && item.kind === 'paper' ) {
            event.preventDefault();
            expandMapPaper( item );
            ( byId( group.id ) || byId( 'nodes' ).firstElementChild || byId( 'whole-map' ) ).focus( {
                preventScroll: true,
            } );
        }
    };
    return group;
}

function renderMap() {
    if ( !byId( 'stage' ).clientWidth ) return;
    const selected = items.get( state.selected );
    const paper = paperFor( selected );
    const stage = mapStage();
    const layout = currentLayout( selected, paper, stage );
    const boxes = new Map( layout.nodes.map( ( node ) => [ node.id, node.box ] ) );
    byId( 'edges' ).replaceChildren(
        ...( layout.edges || [] ).map( ( edge ) => mapEdge( edge, boxes, paper ) ),
    );
    byId( 'nodes' ).replaceChildren( ...layout.nodes.map( mapNode ).filter( Boolean ) );
    state.bounds = layout.bounds;
    const layoutKey = [
        state.view,
        state.focus,
        state.view === 'dependency' ? state.selected : '',
        state.edgeKind,
        state.tier,
        state.cluster,
        state.neighborhood,
        stage.w,
        stage.h,
    ].join( '|' );
    if ( state.layoutKey !== layoutKey ) {
        resetPose();
        state.layoutKey = layoutKey;
    }
    const noMatch = ( state.query || state.kind !== 'all' ) && ![ ...items.values() ].some( matches );
    const noNodes = !layout.nodes.length;
    byId( 'map-empty' ).hidden = !( noMatch || noNodes );
    byId( 'map-empty' ).textContent = noMatch
        ? 'No matching items. Clear the filter or change the item type.'
        : state.view === 'dependency'
          ? 'No claims have been recorded yet. Links between results require evidence of where each result is used.'
          : 'No items in this scope.';
    byId( 'map-hint' ).textContent =
        state.view === 'atlas'
            ? 'Select a paper to read it. Press the right arrow to expand it. Drag to pan.'
            : edgeLabels[ state.edgeKind ] +
              ' · Connections: ' +
              ( layout.edges?.length || 0 ) +
              ' · Select a connection for evidence. Press the right arrow on a paper to see its network.';
}

function inspectAction( event ) {
    const button = event.target.closest( 'button' );
    if ( !button ) return;
    if ( button.dataset.select ) return emit( 'open-paper', button.dataset.select );
    if ( button.dataset.edge ) return showEdge( button.dataset.edge );
    if ( button.id === 'enter-paper' ) {
        state.focus = paperFor( items.get( state.selected ) ).id;
        state.edgeId = null;
        state.view = 'atlas';
    } else if ( button.id === 'expand-neighbors' ) {
        resetFilters();
        Object.assign( state, {
            edgeId: null,
            view: 'dependency',
            edgeKind: 'cites',
            neighborhood: true,
        } );
    }
}

function zoom( factor ) {
    if ( !state.pose ) return;
    const p = state.pose;
    const w = p.w * factor;
    const h = p.h * factor;
    if ( w < 100 || w > 10000 ) return;
    setPose( { x: p.x + ( p.w - w ) / 2, y: p.y + ( p.h - h ) / 2, w, h } );
}

function bindMapGestures() {
    const map = byId( 'map' );
    let drag = null;
    map.addEventListener(
        'wheel',
        ( e ) => {
            if ( e.ctrlKey || e.metaKey ) {
                e.preventDefault();
                zoom( e.deltaY > 0 ? 1.1 : 0.9 );
            }
        },
        { passive: false },
    );
    map.addEventListener( 'pointerdown', ( e ) => {
        if ( e.button !== 0 || drag ) return;
        state.dragged = false;
        drag = { x: e.clientX, y: e.clientY, p: { ...state.pose }, id: e.pointerId };
    } );
    map.addEventListener( 'pointermove', ( e ) => {
        if ( !drag || drag.id !== e.pointerId ) return;
        const dx = e.clientX - drag.x;
        const dy = e.clientY - drag.y;
        if ( Math.hypot( dx, dy ) < 5 && !state.dragged ) return;
        state.dragged = true;
        if ( !map.hasPointerCapture( e.pointerId ) ) map.setPointerCapture( e.pointerId );
        const rect = map.getBoundingClientRect();
        const scale = Math.max( drag.p.w / rect.width, drag.p.h / rect.height );
        setPose( { ...drag.p, x: drag.p.x - dx * scale, y: drag.p.y - dy * scale } );
    } );

    const stop = ( e ) => {
        if ( !drag || drag.id !== e.pointerId ) return;
        if ( map.hasPointerCapture( drag.id ) ) map.releasePointerCapture( drag.id );
        drag = null;
    };

    map.addEventListener( 'pointerup', stop );
    map.addEventListener( 'pointercancel', stop );
    map.addEventListener( 'lostpointercapture', stop );
}

function leaveFocus( event ) {
    if ( event.key === 'Escape' && byId( 'stage' ).clientWidth ) state.focus = null;
}
let observer;
onMounted( () => {
    bindMapGestures();
    renderMap();
    let size = mapStage();
    observer = new ResizeObserver( () => {
        if ( !byId( 'stage' ).clientWidth ) return;
        const next = mapStage();
        if ( next.w === size.w && next.h === size.h ) return;
        size = next;
        renderMap();
    } );
    observer.observe( byId( 'stage' ) );
    window.addEventListener( 'keydown', leaveFocus );
} );
watch(
    () => [
        state.query,
        state.kind,
        state.view,
        state.edgeKind,
        state.tier,
        state.cluster,
        state.focus,
        state.neighborhood,
        state.selected,
    ],
    renderMap,
    { flush: 'sync' },
);
watch(
    () => [ state.selected, state.tab, state.edgeId ],
    () => {
        const panel = byId( 'detail-content' );
        if ( !panel ) return;
        const reader = panel.closest( '.reader' );
        reader.scrollTop = 0;
        if ( window.innerWidth <= 900 && state.tab === 'evidence' )
            panel.scrollIntoView( { block: 'start' } );
    },
    { flush: 'post' },
);
onBeforeUnmount( () => {
    observer.disconnect();
    window.removeEventListener( 'keydown', leaveFocus );
} );
</script>

<template>
    <aside class="outline" aria-labelledby="topic">
        <header class="outline-heading">
            <h1 id="topic">{{ data.scope.topic }}</h1>
        </header>
        <label class="search-label" for="search">Filter tasks and claims</label>
        <div class="search-wrap">
            <span aria-hidden="true">⌕</span>
            <input
                id="search"
                v-model="state.query"
                type="text"
                placeholder="Task or claim title"
                autocomplete="off"
            />
        </div>
        <label class="sr-only" for="kind-filter">Item type</label>
        <select id="kind-filter" v-model="state.kind">
            <option value="all">All items</option>
            <option value="paper">Papers</option>
            <option value="task">Tasks</option>
            <option value="claim">Claims</option>
        </select>
        <div id="tree" class="tree">
            <div v-for="{ paper, children } in tree" :key="paper.id" class="tree-group">
                <button
                    class="tree-paper"
                    :class="{ selected: state.selected === paper.id }"
                    :data-select="paper.id"
                    @click="select( paper.id )"
                >
                    <span class="paper-code">{{ paper.year }}</span>
                    <span>
                        {{ paper.shortTitle }}
                        <small>
                            {{ paper.tier === 'core' ? 'Core' : 'Related' }} ·
                            {{ paper.citationCount ?? '—' }} citations
                        </small>
                    </span>
                </button>
                <button
                    v-for="item in children"
                    :key="item.id"
                    class="tree-child"
                    :class="{ selected: state.selected === item.id }"
                    :data-select="item.id"
                    @click="select( item.id )"
                    v-html="rich( item.title )"
                ></button>
            </div>
        </div>
        <p id="search-status" class="search-status" role="status">{{ searchStatus }}</p>
        <footer class="outline-footer">
            <span class="tiny-rule" aria-hidden="true"></span>
            <p>
                Inclusion does not establish validity
                <br />
                Tasks identify work to do
                <br />
                Numerical results cover the cases tested
            </p>
        </footer>
    </aside>

    <div class="center">
        <section aria-label="Research map" id="map-panel" class="map-panel">
            <header class="map-heading">
                <nav id="breadcrumbs" class="breadcrumbs" aria-label="Map location">
                    <button id="whole-map" @click="state.focus = null">Research atlas</button>
                    <span>/</span>
                    <span>{{ state.focus ? items.get( state.focus ).shortTitle : paperCounts }}</span>
                </nav>
                <div class="view-switch" role="group" aria-label="Map view">
                    <button
                        type="button"
                        id="atlas-view"
                        :class="{ active: state.view === 'atlas' }"
                        :aria-pressed="state.view === 'atlas'"
                        @click="state.view = 'atlas'"
                    >
                        Map
                    </button>
                    <button
                        type="button"
                        id="dependency-view"
                        :class="{ active: state.view === 'dependency' }"
                        :aria-pressed="state.view === 'dependency'"
                        @click="state.view = 'dependency'"
                    >
                        Relations
                    </button>
                </div>
            </header>
            <div class="graph-filters" role="group" aria-label="Filter the map">
                <label for="level-filter" class="sr-only">Paper scope</label>
                <select id="level-filter" v-model="state.tier">
                    <option value="all">Core and related</option>
                    <option value="core">Core only</option>
                    <option value="secondary">Related only</option>
                </select>
                <label for="cluster-filter" class="sr-only">Research area</label>
                <select id="cluster-filter" v-model="state.cluster">
                    <option value="all">All areas</option>
                    <option v-for="area in clusters" :key="area" :value="area">{{ area }}</option>
                </select>
                <button type="button" id="show-all" @click="resetFilters">Show all</button>
            </div>
            <div
                id="relation-controls"
                class="relation-controls"
                :hidden="state.view !== 'dependency'"
            >
                <label for="edge-kind">Relations</label>
                <select id="edge-kind" v-model="state.edgeKind">
                    <option value="uses">Uses a result</option>
                    <option value="cites">Citation</option>
                    <option value="propagates_issue">Issue propagation</option>
                    <option value="repairs">Revision</option>
                </select>
                <span>{{ directions[ state.edgeKind ] }}</span>
            </div>
            <div class="map-stage" id="stage">
                <svg
                    id="map"
                    role="group"
                    aria-label="Research map. Select a paper, task, or claim."
                    aria-describedby="map-hint"
                    viewBox="0 0 820 580"
                >
                    <defs>
                        <marker
                            id="arrow"
                            viewBox="0 0 10 10"
                            refX="9"
                            refY="5"
                            markerWidth="7"
                            markerHeight="7"
                            orient="auto-start-reverse"
                        >
                            <path d="M 0 0 L 10 5 L 0 10 z" />
                        </marker>
                    </defs>
                    <g id="edges"></g>
                    <g id="nodes"></g>
                </svg>
                <p id="map-empty" class="map-empty" hidden></p>
                <div class="zoom-tools" role="group" aria-label="Map zoom">
                    <button type="button" id="zoom-out" @click="zoom( 1.25 )" aria-label="Zoom out">
                        −
                    </button>
                    <button type="button" id="zoom-in" @click="zoom( 0.8 )" aria-label="Zoom in">
                        +
                    </button>
                    <button type="button" id="reset-view" @click="resetPose">Fit to view</button>
                </div>
            </div>
            <footer class="map-caption">
                <p id="map-hint">
                    Open a paper to read it or select a connection to inspect its source.
                </p>
                <div>
                    <span class="legend-box"></span>
                    Core
                    <span class="legend-box secondary"></span>
                    Related
                </div>
            </footer>
            <div class="scope-note">
                <span>Current scope</span>
                <p id="scope-note">{{ data.scope.note }}</p>
            </div>
        </section>
    </div>
    <aside class="reader" aria-label="Item details">
        <div id="reader-heading" v-html="inspector.heading"></div>
        <div class="reader-tabs" role="tablist" aria-label="Reading views">
            <button
                v-for="( label, tab ) in tabs"
                :key="tab"
                type="button"
                role="tab"
                :id="'tab-' + tab"
                aria-controls="detail-content"
                :aria-selected="state.tab === tab"
                :tabindex="state.tab === tab ? 0 : -1"
                :data-tab="tab"
                @click="state.tab = tab"
                @keydown="changeTab"
            >
                {{ label }}
            </button>
        </div>
        <div
            id="detail-content"
            class="detail-content"
            role="tabpanel"
            :aria-labelledby="'tab-' + state.tab"
            tabindex="0"
        >
            <section v-if="inspector.rows?.length" class="map-results">
                <template v-if="items.get( state.selected )?.kind === 'claim'">
                    <h3>Evidence for {{ state.selected }}</h3>
                    <LeanStep
                        :key="state.selected"
                        :claim="inspector.rows[ 0 ].claim"
                        :section="inspector.rows[ 0 ].section"
                    />
                    <button
                        class="map-read"
                        type="button"
                        @click="emit( 'open-paper', state.selected, null, $event.currentTarget )"
                    >
                        Read result in paper →
                    </button>
                </template>
                <template v-else>
                    <h3>Results and checks</h3>
                    <button
                        v-for="row in inspector.rows"
                        :key="row.section + row.claim.id"
                        class="map-result-link"
                        type="button"
                        :data-claim="row.claim.id"
                        @click="select( row.claim.id )"
                    >
                        <strong>
                            {{ row.code }} · {{ row.numbering.caption || row.claim.number }}
                        </strong>
                        <span v-html="rich( row.claim.title )"></span>
                        <span v-if="row.section === 'theory' && !row.lean?.kind">
                            {{ row.lean ? 'Lean · Not verified' : 'Lean index unavailable' }}
                        </span>
                        <span
                            v-for="kind in resultMarks( row )"
                            :key="kind"
                            class="check-tag"
                            :data-check="kind"
                        >
                            {{ marks[ kind ].label }}
                        </span>
                    </button>
                </template>
            </section>
            <div @click="inspectAction" v-html="inspector.content"></div>
        </div>
        <footer class="reader-footer">
            Built on ATLAS / Autoform layout · MIT
            <br />
            <a
                href="https://github.com/facebookresearch/autoform-bot"
                target="_blank"
                rel="noopener"
            >
                Upstream source ↗
            </a>
            <span>Independent research project</span>
        </footer>
    </aside>
</template>

<style scoped>
.reader,
.detail-content,
.map-results {
    min-width: 0;
    overflow-wrap: anywhere;
}
.map-results {
    margin-bottom: 1.1rem;
}
.map-result-link,
.map-read {
    color: #123e43;
    border: 1px solid #c5d3d7;
    background: #fcfdfd;
    white-space: normal;
    overflow-wrap: anywhere;
    text-align: left;
    font:
        14px/1.45 system-ui,
        sans-serif;
    padding: 0.55rem 0.65rem;
    border-radius: 5px;
}
.map-result-link {
    display: grid;
    width: 100%;
    gap: 0.3rem;
    margin-top: 0.5rem;
    justify-items: start;
}
.map-result-link:hover,
.map-read:hover {
    border-color: #276597;
    background: #eef7fc;
}
.map-results :deep(.lean-step) {
    padding: 10px;
    min-width: 0;
}
.map-results :deep(.lean-code) {
    max-height: min(52vh, 440px);
}
.map-results :deep(.source-header) {
    flex-wrap: wrap;
}
@media (max-width: 1150px) {
    .reader-tabs {
        padding-inline: 8px;
    }
    .reader-tabs button {
        white-space: normal;
        line-height: 1.3;
        font-size: 13px;
    }
}
</style>
