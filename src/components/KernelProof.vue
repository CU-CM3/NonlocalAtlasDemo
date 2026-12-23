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
    excerpt,
    kernelHref,
    loadCatalog,
    saveFile,
    scopeNote,
    sourceLines,
    targetProof,
} from '../kernel.js';

const props = defineProps( {
    claim: Object,
    declaration: String,
    embedded: Boolean,
} );
const kernel = inject( 'kernel' );
const memory = inject( 'leanReading' );
const library = shallowRef( null );
const viewer = ref( null );
const choice = ref( null );
const path = ref( [] );
const failed = ref( false );
const copying = ref( '' );
const full = ref( false );
const wrapped = ref( false );
const root = ref( null );
const entry = computed( () => targetProof( kernel, props.claim?.id ) );
const choices = computed( () => entry.value?.names || [ props.declaration ].filter( Boolean ) );
const current = computed( () => path.value.at( -1 ) || choice.value || choices.value[ 0 ] );
const item = computed( () => library.value?.declarations.get( current.value ) );
const moduleFile = computed( () => library.value.modules.get( item.value.module ) );
const intro = computed( () => scopeNote( library.value, item.value ) );
const source = computed( () => excerpt( library.value, item.value, full.value ) );
const rows = computed( () => sourceLines( source.value, full.value ? 1 : item.value.start ) );
const origin = computed(
    () => ( props.embedded ? 'inline:' : 'page:' ) + ( props.claim?.id || props.declaration ),
);
const state = memory.get( origin.value ) || { positions: new Map() };
let active = true;
let timer;

if ( state.name && choices.value.includes( state.name ) ) {
    choice.value = state.name;
    path.value = state.path || [];
    wrapped.value = state.wrapped;
    full.value = state.full;
}

function remember() {
    if ( !item.value ) return;
    const pane = viewer.value;
    if ( pane?.clientHeight ) {
        state.positions.set( current.value + ':' + full.value, [ pane.scrollLeft, pane.scrollTop ] );
    }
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
    const line = pane.querySelector( '[data-start]' );
    const offset = full.value && line ? Math.max( 0, line.offsetTop - 24 ) : 0;
    pane.scrollTo( ...( state.positions.get( current.value + ':' + full.value ) || [ 0, offset ] ) );
}

async function load() {
    failed.value = false;
    try {
        const catalog = await loadCatalog( kernel );
        if ( !active ) return;
        library.value = catalog;
        if ( !item.value ) throw new Error( 'Unknown declaration' );
        await nextTick();
        restore();
    } catch {
        if ( active ) failed.value = true;
    }
}

async function select( name, mode ) {
    remember();
    copying.value = '';
    if ( mode === 'file' ) full.value = !full.value;
    else {
        full.value = false;
        if ( mode === 'up' ) path.value = path.value.slice( 0, -1 );
        else if ( mode === 'child' ) path.value = [ ...path.value, name ];
        else {
            path.value = [];
            choice.value = name;
        }
    }
    await nextTick();
    restore();
    if ( mode === 'child' || mode === 'up' ) {
        root.value?.focus( { preventScroll: true } );
        root.value?.scrollIntoView( { block: 'nearest' } );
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

onMounted( load );
onBeforeUnmount( () => {
    active = false;
    clearTimeout( timer );
    remember();
} );
watch(
    () => props.declaration,
    () => {
        if ( props.declaration && choices.value.includes( props.declaration ) )
            select( props.declaration );
    },
);
defineExpose( { restore, remember } );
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
                    @click="select( name )"
                >
                    {{ i + 1 }} · {{ name.split( '.' ).at( -1 ) }}
                </button>
            </div>
            <div v-if="path.length" class="return">
                <button type="button" @click="select( null, 'up' )">← Back one step</button>
                <button v-if="path.length > 1" type="button" @click="select( choice || choices[ 0 ] )">
                    Original declaration
                </button>
                <span>Dependency · depth {{ path.length }}</span>
            </div>
            <p class="decl">
                <code>{{ item.name }}</code>
            </p>
            <p v-if="intro" class="scope-copy">{{ intro }}</p>
            <details class="checked-type" :key="item.name">
                <summary>Type checked by Lean</summary>
                <p>
                    Lean includes variables and assumptions introduced above the excerpt. Its
                    standard display can abbreviate proof terms.
                </p>
                <pre tabindex="0" :aria-label="item.name + ' type'"><code>{{ item.signature }}</code></pre>
            </details>
            <div class="source-header">
                <span>{{ moduleFile.filename }} · {{ item.start }}–{{ item.end }}</span>
                <div class="switch">
                    <button type="button" :aria-pressed="full" @click="select( null, 'file' )">
                        {{ full ? 'Excerpt' : 'Full file' }}
                    </button>
                    <button type="button" :aria-pressed="wrapped" @click="wrapped = !wrapped">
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
                :data-start="row.number === item.start ? '' : undefined"
                :data-line="row.number"
                :class="{ marked: full && item.start <= row.number && row.number <= item.end }"
                ><span v-for="( token, index ) in row.tokens" :key="index" :class="token.type">{{ token.text }}</span></span></code></pre>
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
                    <template v-if="claim">
                        <dt>Atlas version</dt>
                        <dd>{{ claim.id }} · {{ claim.sourceVersion }} · {{ claim.locator }}</dd>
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
            <a v-if="embedded" :href="kernelHref( claim.id )" class="explore">
                Open in Lean library and download project ↗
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
    font: 13px/1.6 ui-monospace, 'Cascadia Mono', Consolas, monospace;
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
}
</style>
