<script setup>
import { computed, inject, nextTick, onBeforeUnmount, ref } from 'vue';
import { kernelHref, paperProof, proofScopes, targetProof } from '../kernel.js';
import { safeExternalUrl } from '../reading.js';
import KernelProof from './KernelProof.vue';

const { claim, section } = defineProps( {
    claim: { type: Object, required: true },
    section: String,
} );
const modules = inject( 'leanModules', {} );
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
const selected = ref( [ request, resumeName ].find( ( name ) => proof.value?.names.includes( name ) ) || '' );
const opened = ref( Boolean( selected.value ) );
const expanded = ref( opened.value );

function choose( name ) {
    if ( !proof.value.names.includes( name ) ) return;
    selected.value = name;
    bookmark?.( { id: claim.id, section }, name );
}
const panel = ref( null );
function bookmarkOpenProof() {
    if ( !proof.value ) return;
    const names = proof.value.names;
    choose( names.includes( selected.value ) ? selected.value : names[ 0 ] );
}
defineExpose( { bookmarkOpenProof } );

async function toggleProof( event ) {
    if ( !event.currentTarget.isConnected ) return;
    expanded.value = event.currentTarget.open;
    if ( expanded.value ) {
        opened.value = true;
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
const counterexample = computed( () => claim.id === 'N5-T2.1@1' && claim.verdict === 'refuted' );
const memory = inject( 'leanReading' );
const saved = memory.get( claim.id ) || { whole: false, positions: new Map() };
const t = ref( saved.t ?? 19 );
const whole = ref( saved.whole );
const viewer = ref( null );
const line = computed( () => file.value.source.slice( 0, step.value.start ).split( '\n' ).length );
function remember() {
    if ( counterexample.value ) {
        saved.t = t.value;
        memory.set( claim.id, saved );
    }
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
    <details
        v-if="proof"
        class="lean-step release-step"
        :data-lean="claim.id"
        :data-scope="proof.kind"
        :open="expanded"
        @toggle="toggleProof"
    >
        <summary>
            Lean verification · {{ proofScopes[ proof.kind ].label }}
            <span v-if="proof.names.length > 1">· {{ proof.names.length }} declarations</span>
        </summary>
        <p>{{ proofScopes[ proof.kind ].note }}</p>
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
        <KernelProof
            v-if="opened"
            ref="panel"
            :key="claim.id"
            :claim="claim"
            :declaration="selected"
            embedded
            @choose="choose"
        />
    </details>
    <p v-else-if="!kernel" class="no-lean" role="status">
        Lean index unavailable. Reload the page to check this version.
    </p>
    <p v-else-if="kernel && !step" class="no-lean">
        No Lean verification for this result version.
        <a :href="kernelHref( claim.id )">View coverage</a>
    </p>
    <details
        v-if="step"
        class="lean-step"
        :data-lean="claim.id"
        :class="{ counterexample }"
        @toggle="restore"
    >
        <summary>
            {{ proof ? 'Earlier Lean version' : 'Lean 4' }} ·
            {{ counterexample ? 'Counterexample to' : 'Checked lemma for' }}
            {{ claim.number }}
        </summary>
        <p>
            <strong>{{ counterexample ? 'Checked counterexample' : 'Checked step' }}</strong>
            · {{ step.summary }}
        </p>
        <p>
            <strong>{{ counterexample ? 'Scope' : 'Still open' }}</strong>
            · {{ step.pending }}
        </p>
        <div v-if="counterexample" class="witness">
            <strong>Move the middle node toward the line through the other two</strong>
            <p>
                Keep (−¼, ¼) and (¼, ¼) fixed. Put the third point at (0, ¼ + 1/(4t)). Every t &gt;
                1 gives a noncollinear triple. Exactness forces the middle weight to be −πt.
            </p>
            <label>
                Parameter t = {{ t }}
                <input type="range" min="2" max="163" step="1" v-model.number="t" />
            </label>
            <output>
                Middle weight = −{{ t }}π · Absolute error =
                {{ t === 3 ? '0' : Math.abs( t - 3 ) / 16 + 'π' }}
            </output>
            <p class="limits">
                The illustration uses the disk integral π/4 and quadrature π(t + 1)/16. The proof
                below works for arbitrarily large t without using the closed form of the integral.
            </p>
        </div>
        <p v-else class="limits">
            Lean checked this lemma under its stated assumptions. The full paper theorem has not
            been verified here.
        </p>
        <div class="tools">
            <button type="button" @click="switchView">
                {{
                    whole
                        ? counterexample
                            ? 'Show main theorem'
                            : 'Show selected lemma'
                        : 'Show complete file'
                }}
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
.no-lean {
    font:
        13px/1.55 system-ui,
        sans-serif;
    color: #536262;
    margin: 12px 0;
}
.no-lean a {
    color: #255e52;
}
.lean-step.release-step {
    background: #f7fbfa;
    border-color: #abc9bf;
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
.lean-step.counterexample {
    border-color: #d69986;
    background: #fff8f5;
}
.counterexample summary,
.counterexample button {
    color: #893b29;
}
.witness {
    margin: 14px 0;
    padding-block: 10px;
    border-block: 1px solid #c88c7c88;
}
.witness input {
    display: block;
    width: 100%;
    margin: 6px 0 8px;
    accent-color: #b45739;
}
.witness output {
    display: block;
    font-weight: 600;
    font-variant-numeric: tabular-nums;
}
.paper-galaxy .lean-step {
    background: #10283d;
    border-color: var(--star-edge);
    color: var(--star-ink);
}
.paper-galaxy .no-lean {
    color: var(--star-ink, #e5f3ff);
}
.paper-galaxy .cited-edition a,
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
