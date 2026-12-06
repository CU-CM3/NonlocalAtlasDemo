import { mapLayout, dependencyLayout, tieredLayout, edgeLabels } from './graph-adapter.js';
import { createDiscoveryView } from './discovery-view.js';
import { publicDiscovery } from './discovery.js';
import { rich, escapeText as esc, externalLink as link } from './reading.js';
import { networkPage, mountNetwork } from './paper-network.js';
import { createReadingWindow, createConnectionWindow } from './reading-window.js';

import { auditCards, itemInspector, workflowLabels, verdictLabels } from './item-inspector.js';

const byId = ( id ) => document.getElementById( id );

const state = {
    data: null,
    selected: null,
    tab: 'source',
    mode: 'reading',
    readingQuery: '',
    showSecondary: true,
    view: 'dependency',
    focus: null,
    query: '',
    kind: 'all',
    edgeKind: 'cites',
    bounds: null,
    pose: null,
    dragged: false,
    tier: 'all',
    cluster: 'all',
    neighborhood: false,
    edgeId: null,
    step: 0,
    run: null,
    busy: false,
    controller: null,
};

const { renderRun, runAgent } = createDiscoveryView( { document, state, openPaper } );
const items = new Map();
let readingWindow;
let connectionWindow;
let unmountNetwork;

function paperFor( item ) {
    return item.kind === 'paper' ? item : items.get( item.paperId );
}

function matches( item ) {
    const q = state.query.trim().toLowerCase();
    return (
        ( state.kind === 'all' || state.kind === item.kind ) &&
        ( !q ||
            [ item.id, item.title, item.shortTitle, item.doi, ...( item.authors || [] ) ]
                .join( ' ' )
                .toLowerCase()
                .includes( q ) )
    );
}

function select( id, goMap = false ) {
    if ( !items.has( id ) ) return;
    if ( state.focus && paperFor( items.get( id ) ).id !== state.focus ) state.focus = null;
    state.edgeId = null;
    state.selected = id;
    if ( goMap ) {
        state.mode = 'map';
        state.focus = null;
        state.view = 'atlas';
    }
    history.replaceState( null, '', '#' + encodeURIComponent( id ) );
    render();
}

function treeGroup( paper ) {
    if ( state.tier !== 'all' && paper.tier !== state.tier ) return '';
    if ( state.cluster !== 'all' && paper.cluster !== state.cluster ) return '';
    const expanded = state.selected === paper.id || state.query || state.kind !== 'all';
    const children = expanded
        ? [ ...items.values() ].filter( ( item ) => item.paperId === paper.id && matches( item ) )
        : [];
    if ( !matches( items.get( paper.id ) ) && !children.length ) return '';
    const buttons = children
        .map(
            ( item ) => `<button class="tree-child ${state.selected === item.id ? 'selected' : ''}"
        data-select="${esc( item.id )}">${rich( item.title )}</button>`,
        )
        .join( '' );
    return `<div class="tree-group">
        <button class="tree-paper ${state.selected === paper.id ? 'selected' : ''}" data-select="${esc( paper.id )}">
            <span class="paper-code">${esc( paper.id )}</span><span>${esc( paper.shortTitle )}
                <small>${esc( paper.year )} · ${paper.tier === 'core' ? 'Core' : 'Related'} · ${esc( paper.citationCount ?? '—' )} citations</small>
            </span>
        </button>${buttons}
    </div>`;
}

function renderTree() {
    const tree = byId( 'tree' );
    tree.innerHTML = state.data.papers.map( treeGroup ).join( '' );
    const buttons = [ ...tree.querySelectorAll( '[data-select]' ) ];
    const count = buttons.filter( ( button ) => matches( items.get( button.dataset.select ) ) ).length;
    const message = count
        ? `${count} matching ${count === 1 ? 'item' : 'items'}`
        : 'No matches. Try a title or DOI.';
    byId( 'search-status' ).textContent = state.query || state.kind !== 'all' ? message : '';
}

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
    state.edgeId = id;
    state.tab = 'review';
    renderReader();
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
    const endpoints = `${edge.from} → ${edge.to}`;
    const connected = edge.from === paper.id || edge.to === paper.id;
    const line = svg( 'path', {
        d: edgeRoute( edge, boxes.get( edge.from ), boxes.get( edge.to ) ),
        class: `edge ${edge.kind}${connected ? ' connected' : ''}`,
        'marker-end': 'url(#arrow)',
        role: 'button',
        tabindex: 0,
        'aria-label': `${label} evidence for ${endpoints}`,
    } );
    const title = svg( 'title' );
    title.textContent = `${label}: ${endpoints}; ${edge.rationale}`;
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
    render();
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
            ? [ item.paperId, item.number || item.claimKind || 'Claim' ].join( ' · ' )
            : item.title;
    group.append( title );
    if ( item.kind === 'paper' ) {
        addText( group, item.shortTitle, box.x + 13, box.y + 26, box.w - 26, 17, 'node-title', 1 );
        addText(
            group,
            `${item.id}  /  ${item.year}  ·  ${item.tier === 'core' ? 'Core' : 'Related'} · ${item.citationCount ?? '—'} citations`,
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
                : verdictLabels[ item.verdict ],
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

    group.onclick = ( event ) => {
        event.stopPropagation();
        if ( !state.dragged ) select( node.id );
    };
    group.ondblclick = ( event ) => {
        event.preventDefault();
        if ( item.kind === 'paper' ) expandMapPaper( item );
    };
    group.onkeydown = ( event ) => {
        if ( event.key === 'Enter' || event.key === ' ' ) {
            event.preventDefault();
            select( node.id );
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

function renderMapControls() {
    const scope = state.focus ? items.get( state.focus ).shortTitle : '5 core · 10 related';
    byId( 'breadcrumbs' ).innerHTML =
        `<button id="whole-map">Research atlas</button><span> / </span><span>${esc( scope )}</span>`;
    byId( 'whole-map' ).onclick = () => {
        state.focus = null;
        renderMap();
    };
    for ( const name of [ 'atlas', 'dependency' ] ) {
        const button = byId( name + '-view' );
        button.classList.toggle( 'active', state.view === name );
        button.setAttribute( 'aria-pressed', String( state.view === name ) );
    }
    const controls = byId( 'relation-controls' );
    controls.hidden = state.view !== 'dependency';
    controls.querySelector( 'span' ).textContent = {
        uses: 'Paper using the result → source',
        cites: 'Citing paper → cited paper',
        propagates_issue: 'Affected result → upstream issue',
        repairs: 'Revised version → original version',
    }[ state.edgeKind ];
}

function renderMap() {
    renderMapControls();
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
        ? 'No matching items. Clear the search or change the item type.'
        : state.view === 'dependency'
          ? 'No claims have been recorded yet. Links between results require evidence of where each result is used.'
          : 'No items in this scope.';
    byId( 'map-hint' ).textContent =
        state.view === 'atlas'
            ? 'Click to read, double-click to expand, or drag to pan'
            : edgeLabels[ state.edgeKind ] +
              ' · Connections: ' +
              ( layout.edges?.length || 0 ) +
              ' · Select a connection for evidence or double-click a paper to see its network.';
}

function bindInspector() {
    byId( 'detail-content' ).onclick = ( event ) => {
        const button = event.target.closest( 'button' );
        if ( !button ) return;
        if ( button.dataset.select ) return openPaper( button.dataset.select );
        if ( button.dataset.edge ) return showEdge( button.dataset.edge );
        if ( button.id === 'enter-paper' ) {
            state.focus = paperFor( items.get( state.selected ) ).id;
            state.edgeId = null;
            state.view = 'atlas';
            state.mode = 'map';
            render();
        } else if ( button.id === 'expand-neighbors' ) {
            Object.assign( state, {
                focus: null,
                edgeId: null,
                view: 'dependency',
                edgeKind: 'cites',
                mode: 'map',
                neighborhood: true,
                tier: 'all',
                cluster: 'all',
            } );
            byId( 'level-filter' ).value = byId( 'cluster-filter' ).value = 'all';
            render();
        }
    };
}

function renderReader() {
    for ( const button of document.querySelectorAll( '[data-tab]' ) ) {
        const active = button.dataset.tab === state.tab;
        button.setAttribute( 'aria-selected', String( active ) );
        button.tabIndex = active ? 0 : -1;
    }
    const panel = byId( 'detail-content' );
    panel.setAttribute( 'aria-labelledby', 'tab-' + state.tab );
    const { heading, content } = itemInspector( {
        data: state.data,
        items,
        selected: state.selected,
        edgeId: state.edgeId,
        tab: state.tab,
    } );
    byId( 'reader-heading' ).innerHTML = heading;
    panel.innerHTML = content;
}

const stages = [
    [ 'Discover papers', 'Inspect candidates and citation counts' ],
    [ 'Select core papers', 'Cover the relevant theory and methods' ],
    [ 'Find related papers', 'Follow citations and shared methods' ],
    [ 'Check links', 'Compare source references with DOI records' ],
    [ 'Review claims', 'Inspect results and rerun examples' ],
];

function paperRows( papers ) {
    return papers
        .map(
            ( paper ) => `
                <button class="paper-row" data-select="${esc( paper.id )}">
                    <span>
                        <strong>${esc( paper.id )} · ${esc( paper.shortTitle )}</strong>
                        <small>${esc( paper.year )} · ${esc( paper.cluster )}</small>
                    </span>
                    <span>${esc( paper.citationCount ?? '—' )}<small>Crossref citations</small></span>
                </button>
            `,
        )
        .join( '' );
}

function workflowStep( step, data ) {
    const core = data.papers.filter( ( paper ) => paper.tier === 'core' );
    switch ( step ) {
        case 0:
            return `<h2>Where the candidates came from</h2>
            <p>Three searches covered nonlocal diffusion, volume constraints, and vector calculus.
                Records were filtered by year and topic, then deduplicated by DOI and title.</p>
            <p>Use Paper search to rerun the search and download the results.
                The suggested core papers are ranked within the returned records.</p>
            <button data-open-agent>Open paper search</button>`;
        case 1:
            return `<h2>Why these five core papers?</h2>
            <p>They cover operator calculus, asymptotic compatibility, spectral methods, Neumann
                constraints, and vector-valued reproducing-kernel discretization. Full-text
                availability and unresolved review questions affected the selection.</p>
            ${paperRows( core )}`;
        case 2: {
            const related = data.papers.filter( ( paper ) => paper.tier === 'secondary' );
            return `<h2>${related.length} closely related papers</h2>
            <p>Each cites at least one core paper. The records describe the contribution, its
                scope, and the supporting source.</p>
            ${paperRows( related )}`;
        }
        case 3: {
            const citations = data.edges.filter( ( edge ) => edge.kind === 'cites' );
            const matches = new Set(
                data.audits
                    .filter(
                        ( audit ) =>
                            audit.targetType === 'edge' &&
                            audit.method === 'crossref_metadata' &&
                            audit.result === 'matched',
                    )
                    .map( ( audit ) => audit.targetId ),
            );
            const matched = citations.filter( ( edge ) => matches.has( edge.id ) ).length;
            const records = citations
                .map(
                    ( edge ) => `
                        <details class="relation-detail">
                            <summary>${esc( edge.from )} → ${esc( edge.to )}</summary>
                            <p>${rich( edge.connectionDetail || edge.rationale )}</p>
                            <p>${esc( edge.locator )}</p>
                            ${link( edge.source, 'Primary source' )}
                            ${auditCards( data.audits.filter( ( audit ) => audit.targetId === edge.id ) )}
                        </details>`,
                )
                .join( '' );
            return `<h2>${citations.length} citations in primary sources, ${matched} independently matched in metadata</h2>
            <p>The remaining ${citations.length - matched} citations have no metadata match.
                The original bibliographies still document them.</p>
            ${records}`;
        }
        case 4: {
            const theorems = core.reduce(
                ( total, paper ) => total + ( paper.theoremIndex?.length || 0 ),
                0,
            );
            return `<h2>${data.claims.length} results and contributions, including ${theorems} core theorems</h2>
            <p>Each record includes the statement, assumptions, notation, source location,
                version, and open questions. The evidence view includes a reproducible
                interior-operator experiment. Proof review and Lean formalization are tracked per claim.</p>
            ${paperRows( core )}
            <button id="open-experiment">Open numerical experiment</button>`;
        }
    }
}

function renderWorkflow( focusSelector ) {
    byId( 'workflow-stages' ).innerHTML = stages
        .map( ( [ title, description ], index ) => {
            const selected = index === state.step;
            return `<button class="stage-card ${selected ? 'active' : ''}" data-step="${index}"
                aria-controls="workflow-detail" ${selected ? 'aria-current="step"' : ''}>
                <span>Recorded</span><strong>${title}</strong><small>${description}</small>
            </button>`;
        } )
        .join( '' );
    byId( 'workflow-detail' ).innerHTML = `
        <div class="workflow-position">Step ${state.step + 1} / ${stages.length}</div>
        ${workflowStep( state.step, state.data )}
        <div class="step-actions">
            <button id="prev-step" ${state.step === 0 ? 'disabled' : ''}>Previous</button>
            <button id="next-step" ${state.step === stages.length - 1 ? 'disabled' : ''}>Next</button>
        </div>`;
    byId( 'workflow-detail' ).scrollTop = 0;
    if ( focusSelector ) {
        const target = document.querySelector( focusSelector );
        target?.focus( { preventScroll: true } );
        target?.scrollIntoView( { block: 'nearest' } );
    }
}

function bindWorkflow() {
    const goToStep = ( step ) => {
        state.step = step;
        renderWorkflow( `[data-step="${step}"]` );
    };
    byId( 'workflow-stages' ).onclick = ( event ) => {
        const button = event.target.closest( '[data-step]' );
        if ( button ) goToStep( Number( button.dataset.step ) );
    };
    byId( 'workflow-detail' ).onclick = ( event ) => {
        const button = event.target.closest( 'button' );
        if ( !button ) return;
        if ( button.dataset.select ) return openPaper( button.dataset.select );
        if ( button.dataset.edge ) return showEdge( button.dataset.edge );
        if ( button.id === 'prev-step' ) return goToStep( state.step - 1 );
        if ( button.id === 'next-step' ) return goToStep( state.step + 1 );
        if ( button.id === 'open-experiment' )
            return openPaper( 'N3', 2, { evidenceId: 'evidence:evidence-N3-interior' } );
        if ( button.hasAttribute( 'data-open-agent' ) ) {
            state.mode = 'discovery';
            render();
            byId( 'agent-topic' ).focus();
        }
    };
}

function render() {
    if ( state.mode !== 'reading' && unmountNetwork ) {
        unmountNetwork();
        unmountNetwork = null;
        byId( 'reading-panel' ).replaceChildren();
    }
    document.querySelector( '.workspace' ).classList.toggle( 'simple-mode', state.mode !== 'map' );
    document.querySelector( '.workspace' ).classList.toggle( 'reading-mode', state.mode === 'reading' );
    for ( const mode of [ 'reading', 'map', 'workflow', 'discovery' ] ) {
        byId( mode + '-panel' ).hidden = state.mode !== mode;
    }
    document.querySelectorAll( '[data-mode]' ).forEach( ( b ) => {
        b.classList.toggle( 'active', b.dataset.mode === state.mode );
        b.setAttribute( 'aria-pressed', b.dataset.mode === state.mode );
    } );
    syncPaperMenu();
    if ( state.mode === 'reading' ) renderReading();
    else if ( state.mode === 'map' ) {
        renderTree();
        renderReader();
        renderMap();
    } else if ( state.mode === 'workflow' ) renderWorkflow();
    else renderRun();
    if ( state.mode !== 'reading' ) byId( 'map-search-status' ).textContent = '';
}

function renderReading() {
    const panel = byId( 'reading-panel' );
    state.network ??= {};
    unmountNetwork?.();
    panel.innerHTML = networkPage( state.data, state.readingQuery, state.showSecondary );
    unmountNetwork = mountNetwork( panel, state.data, state.network, {
        openPaper: ( id, layer, trigger ) => readingWindow.open( id, layer, trigger ),
        openConnection: connectionWindow,
        setScope: ( secondary ) => setPaperScope( secondary, '.paper-scope' ),
    } );
    const count = panel.querySelectorAll( '.network-card' ).length;
    byId( 'map-search-status' ).textContent =
        count + ( count === 1 ? ' paper' : ' papers' ) + ' shown.';

    const search = byId( 'deck-search' );
    const applySearch = ( e ) => {
        if ( e.isComposing ) return;
        const pos = e.target.selectionStart;
        state.readingQuery = e.target.value;
        renderReading();
        const input = byId( 'deck-search' );
        input.focus( { preventScroll: true } );
        if ( pos !== null ) input.setSelectionRange( pos, pos );
    };

    search.oninput = applySearch;
    search.oncompositionend = applySearch;
}

function syncPaperMenu() {
    const papers = state.data.papers;
    for ( const b of document.querySelectorAll( '[data-paper-depth]' ) ) {
        const all = b.dataset.paperDepth === '2';
        b.setAttribute( 'aria-checked', all === !!state.showSecondary );
        b.querySelector( 'small' ).textContent =
            ( all ? papers.length : papers.filter( ( p ) => p.tier === 'core' ).length ) + ' papers';
    }
}

function setPaperScope( secondary, returnTo ) {
    state.network ??= {};
    if ( secondary && !state.showSecondary ) state.network.revealScope = true;
    if ( !secondary && state.showSecondary ) {
        state.network.pose = state.network.overview ? state.network.savedPose : null;
        state.network.overview = false;
    }
    state.showSecondary = secondary;
    state.mode = 'reading';
    render();
    history.replaceState( null, '', location.pathname + location.search );
    document.querySelector( returnTo )?.focus( { preventScroll: true } );
}

function nextControlIndex( key, current, length ) {
    if ( key === 'Home' ) return 0;
    if ( key === 'End' ) return length - 1;
    const step = key === 'ArrowRight' || key === 'ArrowDown' ? 1 : -1;
    return ( current + step + length ) % length;
}

function bindPaperMenu() {
    const nav = byId( 'paper-nav' );
    const trigger = byId( 'paper-menu-trigger' );
    const menu = byId( 'paper-menu-wrap' );
    const options = [ ...menu.querySelectorAll( '[data-paper-depth]' ) ];
    let openByClick = false;

    const open = () => {
        menu.hidden = false;
        trigger.setAttribute( 'aria-expanded', 'true' );
    };

    const close = () => {
        openByClick = false;
        menu.hidden = true;
        trigger.setAttribute( 'aria-expanded', 'false' );
    };

    nav.onpointerenter = ( e ) => {
        if ( e.pointerType === 'mouse' ) open();
    };
    nav.onpointerleave = () => {
        if ( !menu.contains( document.activeElement ) ) close();
    };
    nav.onfocusout = ( e ) => {
        if ( !nav.contains( e.relatedTarget ) ) close();
    };
    trigger.onclick = ( e ) => {
        if ( openByClick && state.mode === 'reading' ) {
            close();
            return;
        }
        if ( state.mode !== 'reading' ) {
            state.mode = 'reading';
            render();
        }
        open();
        openByClick = true;
        if ( e.detail === 0 )
            ( options.find( ( b ) => b.getAttribute( 'aria-checked' ) === 'true' ) || options[ 0 ] ).focus();
    };
    trigger.onkeydown = ( e ) => {
        if ( e.key === 'ArrowDown' || e.key === 'ArrowUp' ) {
            e.preventDefault();
            e.stopPropagation();
            open();
            options[ e.key === 'ArrowUp' ? options.length - 1 : 0 ].focus();
        }
    };
    nav.onkeydown = ( e ) => {
        if ( e.key === 'Escape' ) {
            e.preventDefault();
            close();
            trigger.focus( { preventScroll: true } );
        }
        if (
            options.includes( document.activeElement ) &&
            [ 'ArrowDown', 'ArrowUp', 'Home', 'End' ].includes( e.key )
        ) {
            e.preventDefault();
            const current = options.indexOf( document.activeElement );
            const next = nextControlIndex( e.key, current, options.length );
            options[ next ].focus();
        }
    };
    for ( const option of options )
        option.onclick = () => {
            setPaperScope( option.dataset.paperDepth === '2', '#paper-menu-trigger' );
            close();
        };
    document.addEventListener( 'pointerdown', ( e ) => {
        if ( !nav.contains( e.target ) ) close();
    } );
    window.addEventListener( 'resize', close );
    document.addEventListener(
        'scroll',
        ( e ) => {
            if ( !menu.contains( e.target ) ) close();
        },
        true,
    );
}

function openPaper( id, layer = 1, options = {} ) {
    const item = items.get( id );
    if ( !item ) return;
    const p = paperFor( item );
    state.mode = 'reading';
    state.readingQuery = '';
    if ( p.tier === 'secondary' ) state.showSecondary = true;
    state.selected = id;
    render();
    const readerOptions = item.kind === 'claim' ? { ...options, claimId: item.id } : options;
    readingWindow.open(
        p.id,
        layer,
        document.querySelector( '[data-expand-paper="' + CSS.escape( p.id ) + '"]' ),
        readerOptions,
    );
}

function zoom( factor ) {
    if ( !state.pose ) return;
    const p = state.pose;
    const w = p.w * factor;
    const h = p.h * factor;
    if ( w < 100 || w > 10000 ) return;
    setPose( { x: p.x + ( p.w - w ) / 2, y: p.y + ( p.h - h ) / 2, w, h } );
}

function bindOutline() {
    byId( 'search' ).oninput = ( e ) => {
        state.query = e.target.value;
        renderTree();
        if ( state.mode === 'map' ) renderMap();
    };
    byId( 'kind-filter' ).onchange = ( e ) => {
        state.kind = e.target.value;
        renderTree();
        if ( state.mode === 'map' ) renderMap();
    };
    byId( 'tree' ).onclick = ( event ) => {
        const button = event.target.closest( '[data-select]' );
        if ( button ) select( button.dataset.select );
    };

    byId( 'level-filter' ).onchange = ( e ) => {
        state.tier = e.target.value;
        render();
    };
    byId( 'cluster-filter' ).onchange = ( e ) => {
        state.cluster = e.target.value;
        render();
    };
    byId( 'show-all' ).onclick = () => {
        state.tier = 'all';
        state.cluster = 'all';
        state.neighborhood = false;
        state.focus = null;
        byId( 'level-filter' ).value = 'all';
        byId( 'cluster-filter' ).value = 'all';
        render();
    };
}

function bindDiscoveryControls() {
    byId( 'discovery-search' ).onsubmit = ( e ) => {
        e.preventDefault();
        const topic = byId( 'agent-topic' );
        if ( topic.value.trim().length < 3 ) {
            topic.setCustomValidity( 'Enter at least 3 characters for the search topic.' );
            topic.reportValidity();
            return;
        }
        runAgent( 'discover' );
    };
    byId( 'agent-topic' ).oninput = ( e ) => e.target.setCustomValidity( '' );
    byId( 'run-audit' ).onclick = () => runAgent( 'audit' );
    byId( 'cancel-run' ).onclick = byId( 'cancel-audit' ).onclick = () => state.controller?.abort();
    byId( 'download-run' ).onclick = () => {
        if ( !state.run ) return;
        const a = document.createElement( 'a' );
        a.href = URL.createObjectURL(
            new Blob( [ JSON.stringify( state.run, null, 2 ) ], { type: 'application/json' } ),
        );
        a.download = 'nonlocal-research-run.json';
        a.click();
        setTimeout( () => URL.revokeObjectURL( a.href ), 1000 );
    };
}

function bindNavigation() {
    document.querySelectorAll( '[data-mode]' ).forEach(
        ( b ) =>
            ( b.onclick = () => {
                state.mode = b.dataset.mode;
                render();
            } ),
    );
    bindPaperMenu();
    document.querySelectorAll( '[data-tab]' ).forEach( ( b ) => {
        b.onclick = () => {
            state.tab = b.dataset.tab;
            renderReader();
        };
        b.onkeydown = ( e ) => {
            if ( ![ 'ArrowLeft', 'ArrowRight', 'Home', 'End' ].includes( e.key ) ) return;
            e.preventDefault();
            const tabs = [ 'source', 'review', 'evidence' ];
            const next = nextControlIndex( e.key, tabs.indexOf( state.tab ), tabs.length );
            state.tab = tabs[ next ];
            renderReader();
            byId( 'tab-' + state.tab ).focus();
        };
    } );
}

function bindMapControls() {
    byId( 'atlas-view' ).onclick = () => {
        state.view = 'atlas';
        renderMap();
    };
    byId( 'dependency-view' ).onclick = () => {
        state.view = 'dependency';
        renderMap();
    };
    byId( 'edge-kind' ).onchange = ( e ) => {
        state.edgeKind = e.target.value;
        renderMap();
    };
    byId( 'zoom-in' ).onclick = () => zoom( 0.8 );
    byId( 'zoom-out' ).onclick = () => zoom( 1.25 );
    byId( 'reset-view' ).onclick = resetPose;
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

function bindWindowEvents() {
    window.addEventListener( 'keydown', ( e ) => {
        if ( e.key === 'Escape' && state.mode === 'map' && state.focus ) {
            state.focus = null;
            renderMap();
        }
    } );
    window.addEventListener( 'hashchange', restoreLocation );
    let frame = null;
    const observer = new ResizeObserver( () => {
        if ( frame !== null || state.mode !== 'map' ) return;
        frame = requestAnimationFrame( () => {
            frame = null;
            if ( state.mode === 'map' ) renderMap();
        } );
    } );
    observer.observe( byId( 'stage' ) );
    window.addEventListener( 'pagehide', ( event ) => {
        state.controller?.abort();
        if ( event.persisted ) return;
        observer.disconnect();
        if ( frame !== null ) cancelAnimationFrame( frame );
        unmountNetwork?.();
    } );
}

function restoreLocation() {
    let id;
    let layer;
    try {
        [ id, layer ] = decodeURIComponent( location.hash.slice( 1 ) ).split( '/' );
    } catch {
        return;
    }
    if ( !items.has( id ) ) return;
    openPaper(
        id,
        [ '0', '1', '2' ].includes( layer ) ? Number( layer ) : id.endsWith( '-evidence' ) ? 2 : 1,
    );
}

async function start() {
    const response = await fetch( './data/public.json' );
    if ( !response.ok ) throw new Error( 'Could not load atlas data. Rebuild the site and reload.' );
    state.data = await response.json();

    const clusters = new Set( state.data.papers.map( ( paper ) => paper.cluster ) );
    byId( 'cluster-filter' ).replaceChildren(
        new Option( 'All areas', 'all' ),
        ...[ ...clusters ].map( ( cluster ) => new Option( cluster, cluster ) ),
    );
    for ( const [ name, kind ] of [
        [ 'papers', 'paper' ],
        [ 'tasks', 'task' ],
        [ 'claims', 'claim' ],
    ] )
        for ( const item of state.data[ name ] ) items.set( item.id, { ...item, kind } );
    let initial;
    try {
        initial = decodeURIComponent( location.hash.slice( 1 ) );
    } catch {
        initial = '';
    }
    state.selected = items.has( initial ) ? initial : state.data.papers[ 0 ]?.id;
    if ( !state.selected )
        throw new Error( 'No papers are available. Add paper records and rebuild the site.' );
    byId( 'topic' ).textContent = state.data.scope.topic;
    byId( 'scope-note' ).textContent = state.data.scope.note;
    byId( 'edge-kind' ).value = state.edgeKind;
    readingWindow = createReadingWindow( state.data );
    connectionWindow = createConnectionWindow( state.data, ( id, layer, trigger ) =>
        readingWindow.open( id, layer, trigger ),
    );
    bindOutline();
    bindInspector();
    bindWorkflow();
    bindDiscoveryControls();
    bindNavigation();
    bindMapControls();
    bindMapGestures();
    bindWindowEvents();
    render();
    restoreLocation();
    try {
        const saved = await fetch( './data/discovery.json' );
        if ( !saved.ok ) throw new Error( 'Saved search is unavailable.' );
        const run = publicDiscovery( await saved.json() );
        if ( !state.run ) state.run = run;
    } catch {
        state.snapshotUnavailable = true;
    }
    if ( state.mode === 'discovery' && !state.busy ) renderRun();
}

start().catch( ( error ) => {
    byId( 'reading-panel' ).replaceChildren();
    byId( 'error' ).hidden = false;
    byId( 'error' ).textContent = 'Could not open the atlas. Reload the page to try again.';
    console.error( error );
} );
