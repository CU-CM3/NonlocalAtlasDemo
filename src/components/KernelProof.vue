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
import {
    visibleExcerpt,
    kernelHref,
    proofScopes,
    loadCatalog,
    saveFile,
    scopeNote,
    sourceLines,
    targetProof,
} from '../kernel.js';

const props = defineProps( {
    claim: Object,
    declaration: String,
    trail: Array,
    embedded: Boolean,
} );
const emit = defineEmits( [ 'choose', 'trail' ] );
const kernel = inject( 'kernel' );
const memory = inject( 'leanReading' );
const byId = inject( 'kernelClaims' );
const library = shallowRef( null );
const viewer = ref( null );
const choice = ref( null );
const path = ref( props.trail ? [ ...props.trail ] : [] );
const failed = ref( false );
const copying = ref( '' );
const full = ref( false );
const wrapped = ref( true );
const root = ref( null );
const compactScope = matchMedia( '(max-width: 720px)' ).matches;
const entry = computed( () => targetProof( kernel, props.claim?.id ) );
const choices = computed( () => entry.value?.names || [ props.declaration ].filter( Boolean ) );
const current = computed( () => path.value.at( -1 ) || choice.value || choices.value[ 0 ] );
const item = computed( () => library.value?.declarations.get( current.value ) );
const linked = computed( () => byId.get( item.value?.claim ) );
const moduleFile = computed( () => library.value.modules.get( item.value.module ) );
const intro = computed( () => scopeNote( library.value, item.value ) );
const view = computed( () => visibleExcerpt( library.value, item.value, full.value ) );
const source = computed( () => view.value.source );
const rows = computed( () => sourceLines( source.value, view.value.first ) );
const origin = computed(
    () => ( props.embedded ? 'inline:' : 'page:' ) + ( props.claim?.id || props.declaration ),
);
const saved = history.state?.leanPosition;
const resume =
    saved?.digest === kernel.digest && saved.origin === origin.value && saved.url === location.href
        ? saved
        : null;
const state = memory.get( origin.value ) || resume?.state || { positions: new Map() };
state.modes ??= new Map();
let observer;
let lastWidth;
let active = true;
let timer;

if ( props.declaration && choices.value.includes( props.declaration ) )
    choice.value = props.declaration;
if (
    state.name &&
    ( !choice.value || choice.value === state.name ) &&
    choices.value.includes( state.name )
) {
    choice.value = state.name;
    if ( !props.trail && resume?.state === state ) path.value = state.path || [];
    wrapped.value = state.wrapped;
    full.value = Boolean( state.modes.get( current.value ) );
}

// Store a line and its screen offset. Raw scrollTop points at a different theorem
// after text wrapping or a change of width.
function anchor( pane ) {
    const lines = pane.firstElementChild.children;
    const top = pane.scrollTop;
    let start = 0;
    let end = lines.length;
    while ( start < end ) {
        const mid = Math.floor( ( start + end ) / 2 );
        if ( lines[ mid ].offsetTop < top + 3 ) start = mid + 1;
        else end = mid;
    }
    const target = pane.querySelector( '[data-start]' );
    const line =
        target && Math.abs( target.offsetTop - top - 24 ) <= 2
            ? target
            : lines[ Math.min( start, lines.length - 1 ) ];
    return { number: line.dataset.line, y: line.offsetTop - top, x: pane.scrollLeft };
}

function remember() {
    if ( !item.value ) return;
    const pane = viewer.value;
    // Browser layout can fire a scroll before ResizeObserver. Preserve the
    // pre-resize anchor until restore() sees the new width.
    if ( pane?.clientHeight && pane.clientWidth === lastWidth ) {
        state.positions.set( current.value + ':' + full.value, anchor( pane ) );
    }
    state.modes.set( current.value, full.value );
    Object.assign( state, {
        name: choice.value || choices.value[ 0 ],
        path: [ ...path.value ],
        full: full.value,
        wrapped: wrapped.value,
    } );
    memory.set( origin.value, state );
}

function restore() {
    const pane = viewer.value;
    if ( !pane?.clientHeight || !item.value ) return;
    lastWidth = pane.clientWidth;
    const line = pane.querySelector( '[data-start]' );
    const offset = full.value && line ? Math.max( 0, line.offsetTop - 24 ) : 0;
    const saved = state.positions.get( current.value + ':' + full.value );
    const anchor = saved && pane.querySelector( '[data-line="' + saved.number + '"]' );
    pane.scrollTo( saved?.x || 0, anchor ? anchor.offsetTop - saved.y : offset );
}

function rememberPage() {
    if ( !viewer.value?.clientHeight || !root.value?.isConnected ) return;
    if (
        props.embedded &&
        location.hash.startsWith( '#paper/' ) &&
        !location.hash.includes( encodeURIComponent( props.claim.id ) )
    )
        return;
    remember();
    const leanPosition = {
        digest: kernel.digest,
        origin: origin.value,
        url: location.href,
        y: root.value.getBoundingClientRect().top,
        state,
    };
    history.replaceState( { ...history.state, leanPosition }, '' );
}

async function load() {
    failed.value = false;
    try {
        const catalog = await loadCatalog( kernel );
        if ( !active ) return;
        let parent = choice.value || choices.value[ 0 ];
        for ( const child of path.value ) {
            if ( !catalog.declarations.get( parent )?.requires.includes( child ) ) {
                path.value = [];
                break;
            }
            parent = child;
        }
        library.value = catalog;
        if ( !item.value ) throw new Error( 'Unknown declaration' );
        await nextTick();
        if ( !active ) return;
        restore();
        observer = new ResizeObserver( () => {
            if ( viewer.value?.clientWidth !== lastWidth ) restore();
        } );
        observer.observe( viewer.value );
        if ( resume && resume.state === state && viewer.value?.clientHeight )
            window.scrollBy( 0, root.value.getBoundingClientRect().top - resume.y );
    } catch {
        if ( active ) failed.value = true;
    }
}

async function select( name, mode ) {
    remember();
    copying.value = '';
    if ( mode === 'wrap' ) wrapped.value = !wrapped.value;
    else if ( mode === 'file' ) full.value = !full.value;
    else {
        if ( mode === 'up' ) path.value = path.value.slice( 0, -1 );
        else if ( mode === 'child' ) path.value = [ ...path.value, name ];
        else {
            path.value = [];
            choice.value = name;
            if ( mode === 'choice' ) emit( 'choose', name );
        }
        full.value = Boolean( state.modes.get( current.value ) );
        if ( props.trail && props.trail.join( '/' ) !== path.value.join( '/' ) )
            emit( 'trail', [ ...path.value ] );
    }
    await nextTick();
    restore();
    if ( mode === 'child' || mode === 'up' ) {
        root.value?.focus( { preventScroll: true } );
        root.value?.scrollIntoView( { block: 'start' } );
    }
}

async function copy() {
    clearTimeout( timer );
    try {
        await navigator.clipboard.writeText( source.value );
        copying.value = 'Copied';
    } catch {
        copying.value = 'Select the code and copy it manually.';
    }
    timer = setTimeout( () => {
        copying.value = '';
    }, 3500 );
}

onMounted( () => {
    load();
    window.addEventListener( 'pagehide', rememberPage );
} );
onBeforeUnmount( () => {
    active = false;
    observer?.disconnect();
    window.removeEventListener( 'pagehide', rememberPage );
    clearTimeout( timer );
    remember();
} );
// Root and dependency path are one address. Restoring history must never
// emit a second navigation that clears the path being restored.
watch( [ () => props.declaration, () => props.trail ], async ( [ name, next ] ) => {
    if ( !name || !choices.value.includes( name ) ) return;
    const target = next || [];
    if ( choice.value === name && target.join( '/' ) === path.value.join( '/' ) ) return;
    remember();
    copying.value = '';
    choice.value = name;
    path.value = [ ...target ];
    full.value = Boolean( state.modes.get( current.value ) );
    await nextTick();
    restore();
} );
function showRoot() {
    if ( path.value.length ) select( choice.value || choices.value[ 0 ] );
}

defineExpose( { restore, remember, showRoot } );
</script>

<template>
    <div ref="root" class="kernel-proof" tabindex="-1">
        <p v-if="failed" class="error" role="alert">
            Source unavailable. Check the connection and use the same release for the index and
            code.
            <button type="button" @click="load">Retry</button>
        </p>
        <p v-else-if="!item" role="status">Checking source against the Lean receipt…</p>
        <template v-else>
            <div
                v-if="choices.length > 1"
                class="choices"
                role="group"
                aria-label="Checked statements"
            >
                <button
                    v-for="( name, i ) in choices"
                    :key="name"
                    type="button"
                    :aria-pressed="!path.length && name === current"
                    @click="select( name, 'choice' )"
                >
                    <template v-if="entry.primary">
                        {{ name === entry.primary ? 'Full proof' : 'Step' }}
                    </template>
                    <template v-else>{{ i + 1 }}</template>
                    · {{ name.split( '.' ).at( -1 ) }}
                </button>
            </div>
            <div v-if="path.length" class="return">
                <button type="button" @click="select( null, 'up' )">← Back one step</button>
                <button v-if="path.length > 1" type="button" @click="select( choice || choices[ 0 ] )">
                    Original declaration
                </button>
                <span>Dependency of {{ choice || choices[ 0 ] }} · depth {{ path.length }}</span>
            </div>
            <p class="decl">
                <code>{{ item.name }}</code>
            </p>
            <p v-if="path.length" class="dependency-scope">
                <a v-if="linked" :href="kernelHref( linked.id, current )">
                    {{ linked.id }} · {{ proofScopes[ item.scope ].label }} · {{ linked.locator }} ↗
                </a>
                <span v-else>Supporting declaration · no direct Atlas result link.</span>
            </p>
            <details v-if="intro && compactScope" :key="item.name + '-note'" class="proof-scope">
                <summary>Scope and assumptions</summary>
                <p class="scope-copy">{{ intro }}</p>
            </details>
            <p v-else-if="intro" class="scope-copy">{{ intro }}</p>
            <div class="source-header">
                <span>
                    {{ moduleFile.filename }} · {{ full ? item.start : view.first }}–{{ item.end }}
                </span>
                <div class="switch">
                    <button type="button" :aria-pressed="full" @click="select( null, 'file' )">
                        {{ full ? 'Excerpt' : 'Full file' }}
                    </button>
                    <button type="button" :aria-pressed="wrapped" @click="select( null, 'wrap' )">
                        Wrap
                    </button>
                    <button type="button" @click="copy">Copy</button>
                    <button
                        type="button"
                        @click="saveFile( moduleFile.source, moduleFile.filename.split( '/' ).at( -1 ) )"
                    >
                        Save .lean
                    </button>
                </div>
            </div>
            <span v-if="copying" role="status" class="copy-status">{{ copying }}</span>
            <pre
                ref="viewer"
                class="lean-code"
                :class="{ wrapped }"
                tabindex="0"
                :aria-label="item.name + ' source'"
                @scroll.passive="remember"
            ><code><span
                v-for="row in rows" :key="row.number" class="line"
                :data-start="row.number === ( full ? item.start : view.first ) ? '' : undefined"
                :data-line="row.number"
                :class="{ marked: full && item.start <= row.number && row.number <= item.end }"
                ><span v-for="( token, index ) in row.tokens" :key="index" :class="token.type">{{ token.text }}</span></span></code></pre>
            <details class="checked-type" :key="item.name">
                <summary>Type checked by Lean</summary>
                <p>
                    Lean includes variables and assumptions introduced above the excerpt. Its
                    standard display can abbreviate proof terms.
                </p>
                <pre
                    tabindex="0"
                    :aria-label="item.name + ' type'"
                ><code>{{ item.signature }}</code></pre>
            </details>
            <details v-if="item.requires.length" class="local-deps">
                <summary>Local dependencies · {{ item.requires.length }}</summary>
                <p>Open a declaration used in the Lean type or proof.</p>
                <div class="deps">
                    <button
                        v-for="name in item.requires"
                        :key="name"
                        type="button"
                        @click="select( name, 'child' )"
                    >
                        {{ name }}
                    </button>
                </div>
            </details>
            <details class="receipt">
                <summary>Reproduce and inspect</summary>
                <dl>
                    <template v-if="linked">
                        <dt>Atlas version</dt>
                        <dd>{{ linked.id }} · {{ linked.sourceVersion }} · {{ linked.locator }}</dd>
                    </template>
                    <template v-else>
                        <dt>Atlas version</dt>
                        <dd>No direct result link for this declaration.</dd>
                    </template>
                    <dt>Build module</dt>
                    <dd>
                        <code>lake build {{ item.module }}</code>
                    </dd>
                    <dt>All proofs</dt>
                    <dd>
                        <code>node scripts/audit.mjs</code>
                        from the extracted package.
                    </dd>
                    <dt>Lean</dt>
                    <dd>{{ kernel.toolchain }} · {{ kernel.leanCommit }}</dd>
                    <dt>Mathlib</dt>
                    <dd>{{ kernel.mathlib }}</dd>
                    <dt>Used axioms</dt>
                    <dd>{{ item.axioms.join( ', ' ) || 'None' }}</dd>
                    <dt>File SHA-256</dt>
                    <dd>{{ moduleFile.sha256 }}</dd>
                    <dt>Receipt</dt>
                    <dd>{{ kernel.digest }}</dd>
                </dl>
            </details>
            <a
                v-if="embedded || path.length"
                :href="kernelHref( linked?.id || '', current )"
                class="explore"
            >
                {{
                    path.length
                        ? 'Open this dependency'
                        : 'Open in Lean library and download project'
                }}
                ↗
            </a>
        </template>
    </div>
</template>

<style scoped>
.kernel-proof {
    min-width: 0;
    max-width: 100%;
    color: #213630;
    overflow-wrap: anywhere;
    font:
        14px/1.56 Inter,
        'Segoe UI',
        sans-serif;
    scroll-margin-block-start: 80px;
}
.kernel-proof:focus {
    outline: none;
}
.kernel-proof p {
    margin: 8px 0 12px;
    color: inherit;
    font: inherit;
    text-align: start;
}
.kernel-proof .decl {
    margin-bottom: 5px;
    font-weight: 650;
    color: #114e46;
}
.kernel-proof code {
    font:
        0.95em/1.6 ui-monospace,
        'Cascadia Mono',
        Consolas,
        monospace;
}
.decl code {
    background: transparent;
    padding: 0;
    font-weight: inherit;
}
.source-header,
.switch,
.choices,
.return,
.deps {
    display: flex;
    align-items: center;
    gap: 5px;
    flex-wrap: wrap;
}
.return,
.choices {
    margin: 10px 0;
}
.return {
    color: #4e625c;
    font-size: 13px;
}
.return span {
    padding-left: 5px;
}
.source-header {
    justify-content: space-between;
    margin-top: 13px;
    background: #edf3f1;
    border: 1px solid #cfdcda;
    border-bottom: 0;
    border-radius: 8px 8px 0 0;
    padding: 8px 10px;
    color: #304b43;
    font:
        12px/1.5 ui-monospace,
        Consolas,
        monospace;
}
.kernel-proof button {
    text-align: start;
    padding: 5px 9px;
    min-height: 30px;
    font:
        600 12px/1.35 Inter,
        'Segoe UI',
        sans-serif;
    color: #214b46;
    background: #fff;
    border: 1px solid #bed0cb;
    border-radius: 5px;
    overflow-wrap: anywhere;
    white-space: normal;
    cursor: pointer;
}
.kernel-proof button:hover {
    background: #e0ece6;
}
.kernel-proof button[aria-pressed='true'] {
    background: #1c564f;
    border-color: #1c564f;
    color: white;
}
.lean-code {
    max-height: min(55vh, 540px);
    min-height: 70px;
    max-width: 100%;
    overflow: auto;
    overscroll-behavior: contain;
    overflow-anchor: none;
    padding: 14px 0;
    margin: 0 0 14px;
    position: relative;
    background: #132728;
    color: #f3f8f6;
    border: none;
    border-radius: 0 0 8px 8px;
    font:
        13px/1.65 ui-monospace,
        'Cascadia Mono',
        Consolas,
        monospace;
    text-align: left;
    tab-size: 2;
    white-space: pre;
}
.lean-code code {
    padding: 0;
    display: block;
    width: max-content;
    min-width: 100%;
    color: inherit;
    font: inherit;
    background: transparent;
}
.lean-code .line {
    padding: 0 15px 0 4.5em;
    display: block;
    min-height: 1.65em;
    position: relative;
}
.lean-code .line::before {
    content: attr(data-line);
    user-select: none;
    position: absolute;
    left: 0;
    width: 3.2em;
    text-align: right;
    color: #8baaa8;
}
.lean-code .marked {
    background: #204239;
    box-shadow: inset 3px 0 #94ceb4;
}
.lean-code.wrapped code {
    white-space: pre-wrap;
    width: 100%;
    overflow-wrap: anywhere;
}
.keyword {
    color: #86d8ff;
}
.comment {
    color: #b1c8b3;
}
.string {
    color: #f9d897;
}
.kernel-proof details {
    padding: 9px 0;
    border-top: 1px solid #d6e1dd;
    background: none;
    margin: 0;
    font: inherit;
}
.kernel-proof summary {
    font-weight: 600;
    cursor: pointer;
    color: #275248;
}
.checked-type pre {
    max-height: 48vh;
    overflow: auto;
    white-space: pre-wrap;
    overflow-wrap: anywhere;
    padding: 14px;
    margin: 8px 0;
    border: 1px solid #ccdfd7;
    background: #eef5f0;
    color: #163b36;
    border-radius: 6px;
    text-align: left;
    font:
        13px/1.6 ui-monospace,
        'Cascadia Mono',
        Consolas,
        monospace;
}
.checked-type code {
    padding: 0;
    font: inherit;
    white-space: inherit;
    color: inherit;
    background: transparent;
}
.deps button {
    font:
        12px/1.4 ui-monospace,
        Consolas,
        monospace;
}
.receipt dl {
    display: grid;
    grid-template-columns: minmax(80px, 1fr) 3fr;
    gap: 6px 12px;
    font-size: 13px;
}
.receipt dt {
    font-weight: 600;
}
.receipt dd {
    margin: 0;
}
.explore {
    display: inline-block;
    margin: 5px 0;
    color: #1c5c57;
    font-weight: 600;
}
.kernel-proof .error {
    color: #873d20;
}
.copy-status {
    display: block;
    padding: 6px 12px;
    background: #eef6e8;
    color: #213630;
}
</style>
