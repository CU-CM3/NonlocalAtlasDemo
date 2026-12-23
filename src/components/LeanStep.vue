<script setup>
import { computed, inject, nextTick, onBeforeUnmount, ref } from 'vue';
import {
    kernelHref,
    paperProof,
    declarationKind,
    scopeDescription,
    targetProof,
} from '../kernel.js';
import { safeExternalUrl } from '../reading.js';
import { marks } from '../verification.js';
import KernelProof from './KernelProof.vue';
import NumericalReplay from './NumericalReplay.vue';
import { interiorId, studies } from '../numerical.js';

const { claim, section } = defineProps( {
    claim: { type: Object, required: true },
    section: String,
} );
const modules = inject( 'leanModules', {} );
const replications = inject( 'replications', null );
const interiorAvailable = inject( 'interiorAvailable', false );
const replay = ref( null );
const hasStudy = computed(
    () => Object.hasOwn( studies, claim.id ) && ( section ?? claim.section ) === 'numerical',
);
const kernel = inject( 'kernel', null );
const proof = computed( () => targetProof( kernel, claim.id ) );
const bookmark = inject( 'paperBookmark', null );
const address = new URLSearchParams( location.hash.split( '?' )[ 1 ] );
const request = bookmark ? paperProof( address, section ) : null;
const savedPanel = history.state?.leanPosition;
const resumeName =
    !bookmark &&
    savedPanel?.digest === kernel?.digest &&
    savedPanel?.url === location.href &&
    savedPanel?.origin === 'inline:' + claim.id
        ? savedPanel.state?.name
        : '';
const matrixDeclaration = inject( 'matrixDeclaration', null );
const memory = inject( 'leanReading' );
const selected = ref(
    [ request, matrixDeclaration?.value, resumeName, memory.get( 'inline:' + claim.id )?.name ].find(
        ( name ) => proof.value?.names.includes( name ),
    ) || '',
);
const shownKind = computed( () => declarationKind( proof.value, selected.value ) );
if ( matrixDeclaration ) matrixDeclaration.value = selected.value;
// A result selection is already the reader's request to see its code.
const expanded = ref( true );

function choose( name ) {
    if ( !proof.value.names.includes( name ) ) return;
    selected.value = name;
    if ( matrixDeclaration ) matrixDeclaration.value = name;
    bookmark?.( { id: claim.id, section }, name );
}
const panel = ref( null );
function bookmarkOpenProof() {
    if ( !proof.value ) return;
    panel.value?.showRoot();
    const names = proof.value.names;
    choose( names.includes( selected.value ) ? selected.value : names[ 0 ] );
}
defineExpose( { bookmarkOpenProof, selected } );

async function toggleProof( event ) {
    // The browser emits an initial toggle for an open details element.
    // Never let that event change a paper URL, steal focus or erase a deep link.
    if ( !event.currentTarget.isConnected || event.currentTarget.open === expanded.value ) return;
    expanded.value = event.currentTarget.open;
    if ( expanded.value ) {
        bookmarkOpenProof();
        await nextTick();
        panel.value?.restore();
    } else {
        panel.value?.remember();
        bookmark?.( { id: claim.id, section }, undefined, true );
    }
}
const file = computed( () => modules[ claim.paperId ] );
const step = computed( () => file.value?.steps[ claim.id ] );
const saved = memory.get( claim.id ) || { whole: false, positions: new Map() };
const whole = ref( saved.whole );
const viewer = ref( null );
const line = computed( () => file.value.source.slice( 0, step.value.start ).split( '\n' ).length );
function remember() {
    const pre = viewer.value;
    if ( !pre?.clientHeight ) return;
    saved.positions.set( whole.value, [ pre.scrollLeft, pre.scrollTop ] );
    saved.whole = whole.value;
    memory.set( claim.id, saved );
}
function restore() {
    const pre = viewer.value;
    if ( !pre?.clientHeight ) return;
    const offset = Math.max( line.value - 6, 0 ) * parseFloat( getComputedStyle( pre ).lineHeight );
    pre.scrollTo( ...( saved.positions.get( whole.value ) || [ 0, whole.value ? offset : 0 ] ) );
}
onBeforeUnmount( remember );
async function switchView() {
    remember();
    whole.value = !whole.value;
    saved.whole = whole.value;
    await nextTick();
    restore();
}
const code = computed( () =>
    whole.value ? file.value.source : file.value.source.slice( step.value.start, step.value.stop ),
);

function download() {
    const url = URL.createObjectURL(
        new Blob( [ file.value.source ], { type: 'text/plain;charset=utf-8' } ),
    );
    const link = document.createElement( 'a' );
    link.href = url;
    link.download = claim.paperId + '.lean';
    link.click();
    setTimeout( () => URL.revokeObjectURL( url ), 1000 );
}
</script>

<template>
    <button
        v-if="hasStudy && replications?.results[ claim.id ]"
        class="jump-replay"
        type="button"
        @click="replay?.show()"
    >
        View numerical run ↓
    </button>
    <details
        v-if="proof"
        class="lean-step release-step"
        :data-lean="claim.id"
        :data-scope="shownKind"
        :open="expanded"
        @toggle="toggleProof"
    >
        <summary>
            <span class="check-tag" :data-check="shownKind">{{ marks[ shownKind ].label }}</span>
            <span class="proof-count">
                Checked code · {{ proof.names.length }}
                {{ proof.names.length === 1 ? 'declaration' : 'declarations' }}
            </span>
        </summary>
        <p class="scope-reminder">{{ scopeDescription( claim, proof, selected ) }}</p>
        <KernelProof
            ref="panel"
            :key="claim.id"
            :claim="claim"
            :declaration="selected"
            embedded
            @choose="choose"
        />
        <p class="cited-edition">
            {{ claim.sourceVersion }} · {{ claim.locator }}
            <a
                v-if="safeExternalUrl( claim.sourceUrl )"
                :href="safeExternalUrl( claim.sourceUrl )"
                target="_blank"
                rel="noopener noreferrer"
            >
                Open cited edition ↗
            </a>
        </p>
    </details>
    <p v-else-if="!kernel" class="no-lean" role="status">
        Lean index unavailable. Reload the page to check this version.
    </p>
    <div v-else-if="!step" class="no-lean" :data-unverified="claim.id">
        <strong>Lean · Not verified</strong>
        <p>No checked proof or draft is linked to this result version.</p>
        <a :href="kernelHref( claim.id )">View statement and coverage ↗</a>
    </div>
    <NumericalReplay v-if="hasStudy" :key="'study-' + claim.id" :claim="claim" ref="replay" />
    <p v-if="claim.id === interiorId && !interiorAvailable" class="no-lean" role="status">
        The interior experiment file is unavailable or out of date. Reload to check this result.
    </p>
    <details v-if="step" class="lean-step" :data-lean="claim.id" @toggle="restore">
        <summary>
            {{ proof ? 'Earlier Lean version' : 'Lean 4' }} · Checked lemma for {{ claim.number }}
        </summary>
        <p>
            <strong>Checked step</strong>
            · {{ step.summary }}
        </p>
        <p>
            <strong>Outside the scope of this earlier file</strong>
            · {{ step.pending }}
        </p>
        <p class="limits">
            This earlier file checks a supporting lemma only. For the coverage of this result, see
            the current verification label.
        </p>
        <div class="tools">
            <button type="button" @click="switchView">
                {{ whole ? 'Show selected lemma' : 'Show complete file' }}
            </button>
            <button type="button" @click="download">Download {{ claim.paperId }}.lean</button>
        </div>
        <p class="limits">
            {{ whole ? 'Complete module' : 'Excerpt · see the complete file for definitions' }}
            · {{ claim.paperId }}.lean · line {{ line }}
        </p>
        <pre
            ref="viewer"
            tabindex="0"
            @scroll="remember"
            :aria-label="step.name + ' Lean source'"
        ><code>{{ code }}</code></pre>
        <details>
            <summary>Version and reproducibility</summary>
            <p>{{ claim.id }} · {{ claim.sourceVersion }} · {{ claim.locator }}</p>
            <p>Declaration · Nonlocal.{{ claim.paperId }}.{{ step.name }}</p>
            <p>{{ file.toolchain }} · Mathlib {{ file.mathlib }}</p>
            <p>Axioms · {{ file.axioms.join( ', ' ) }}</p>
            <p>File SHA-256 · {{ file.sha256 }}</p>
            <p>
                In a project with the versions above, check the downloaded file with
                <code>lake env lean {{ claim.paperId }}.lean</code>
                .
            </p>
            <p>
                For all modules, run
                <code>lake env node check.mjs</code>
                in the prepared lean directory.
            </p>
        </details>
    </details>
</template>

<style scoped>
.jump-replay {
    color: #1d5379;
    font:
        600 13px/1.3 system-ui,
        sans-serif;
    padding: 6px 10px;
    margin-block-start: 6px;
    border: 1px solid #afcbdf;
    border-radius: 5px;
    background: #f3f9ff;
    cursor: pointer;
}
.jump-replay:hover,
.jump-replay:focus-visible {
    background: #dfedfa;
}
.no-lean {
    font:
        13px/1.55 system-ui,
        sans-serif;
    color: #536262;
    margin: 12px 0;
    padding: 12px 14px;
    border: 1px solid #d1d9de;
    border-radius: 6px;
    overflow-wrap: anywhere;
}
.no-lean p {
    margin: 4px 0;
    font: inherit;
}
.proof-count {
    margin-inline-start: 8px;
    font-size: 13px;
}
.lean-step.release-step .scope-reminder {
    margin: 8px 0;
    font-size: 13px;
}
.lean-step.release-step .cited-edition {
    font-size: 12px;
    color: #536262;
}
.lean-step.release-step .cited-edition a {
    color: #1c5781;
}
.no-lean a {
    color: #255e52;
}
.lean-step.release-step {
    background: #f6faff;
    border-color: #b4cddd;
    padding: 13px 15px;
    text-align: left;
}
.release-step[data-scope='counterexample'] {
    border-color: #d7bdaa;
    background: #fffaf5;
}
.release-step[data-scope='model'],
.release-step[data-scope='experiment'] {
    border-color: #bdcbda;
    background: #f7f9fd;
}
.lean-step {
    scroll-margin-top: 86px;
    min-width: 0;
    margin-block: 14px;
    padding: 9px 13px;
    border: 1px solid #b9cbc3;
    border-radius: 6px;
    background: #f4f8f5;
    color: #203e32;
    overflow-wrap: anywhere;
    font:
        14px/1.55 system-ui,
        sans-serif;
}
.lean-step summary {
    color: #20503f;
    font-weight: 650;
    cursor: pointer;
}
.lean-step p {
    margin-block: 8px;
    color: #253c34;
}
.lean-step .limits {
    font-size: 13px;
    color: #4d5f56;
}
.lean-step .tools {
    display: flex;
    flex-wrap: wrap;
    gap: 6px 16px;
}
.lean-step button {
    background: none;
    border: 0;
    padding: 5px 0;
    color: #20503f;
    font: inherit;
    text-decoration: underline;
    text-underline-offset: 3px;
    cursor: pointer;
}
.lean-step pre {
    box-sizing: border-box;
    max-height: 55vh;
    max-width: 100%;
    margin: 6px 0 12px;
    padding: 14px;
    overflow: auto;
    background: #172c2a;
    color: #eef9f2;
    border-radius: 4px;
    font:
        13px/1.65 'Cascadia Mono',
        Consolas,
        monospace;
    white-space: pre;
    text-align: left;
}
.lean-step pre code {
    color: inherit;
    background: none;
    font: inherit;
}
.paper-galaxy .lean-step {
    background: #10283d;
    border-color: var(--star-edge);
    color: var(--star-ink);
}
.paper-galaxy .no-lean {
    color: var(--star-ink, #e5f3ff);
}
.paper-galaxy .lean-step.release-step .cited-edition {
    color: var(--star-ink, #e5f3ff);
}
.paper-galaxy .lean-step .tools button,
.paper-galaxy .lean-step.release-step .cited-edition a,
.paper-galaxy .no-lean a {
    color: var(--star-accent, #a3e9ff);
}
.paper-galaxy .lean-step p {
    color: var(--star-ink);
}
.paper-galaxy .lean-step .limits {
    color: var(--star-muted);
}
.paper-galaxy .lean-step > summary {
    color: var(--star-accent);
}
</style>

<style>
.paper-galaxy .kernel-proof,
.paper-galaxy .kernel-proof .return,
.paper-galaxy .kernel-proof .scope-copy,
.paper-galaxy .kernel-proof .receipt,
.paper-galaxy .kernel-proof .dependency-scope {
    color: var(--star-ink, #e5f3ff);
}
.paper-galaxy .kernel-proof .decl,
.paper-galaxy .kernel-proof .decl code,
.paper-galaxy .kernel-proof summary,
.paper-galaxy .kernel-proof a {
    color: var(--star-accent, #a3e9ff);
}
.paper-galaxy .kernel-proof .error {
    color: #ffbd9d;
}
.paper-galaxy .kernel-proof details {
    border-color: var(--star-edge, #597389);
}
.paper-galaxy .kernel-proof button:not([aria-pressed='true']) {
    color: #214b46;
}
</style>
