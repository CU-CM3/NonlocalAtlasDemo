<script setup>
import { computed, inject, nextTick, onBeforeUnmount, ref } from 'vue';

const { claim } = defineProps( { claim: { type: Object, required: true } } );
const modules = inject( 'leanModules', {} );
const file = computed( () => modules[ claim.paperId ] );
const step = computed( () => file.value?.steps[ claim.id ] );
const memory = inject( 'leanReading' );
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
    const url = URL.createObjectURL( new Blob( [ file.value.source ], { type: 'text/plain;charset=utf-8' } ) );
    const link = document.createElement( 'a' );
    link.href = url;
    link.download = claim.paperId + '.lean';
    link.click();
    setTimeout( () => URL.revokeObjectURL( url ), 1000 );
}
</script>

<template>
    <details v-if="step" class="lean-step" :data-lean="claim.id" @toggle="restore">
        <summary>Lean 4 · Checked lemma for {{ claim.number }}</summary>
        <p><strong>Checked step</strong> · {{ step.summary }}</p>
        <p><strong>Still open</strong> · {{ step.pending }}</p>
        <p class="limits">
            Lean checked this lemma under its stated assumptions. The full paper theorem has not
            been verified here.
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
        <pre ref="viewer" tabindex="0" @scroll="remember" :aria-label="step.name + ' Lean source'"><code>{{ code }}</code></pre>
        <details>
            <summary>Version and reproducibility</summary>
            <p>{{ claim.id }} · {{ claim.sourceVersion }} · {{ claim.locator }}</p>
            <p>Declaration · Nonlocal.{{ claim.paperId }}.{{ step.name }}</p>
            <p>{{ file.toolchain }} · Mathlib {{ file.mathlib }}</p>
            <p>Axioms · {{ file.axioms.join( ', ' ) }}</p>
            <p>File SHA-256 · {{ file.sha256 }}</p>
            <p>In a project with the versions above, check the downloaded file with
                <code>lake env lean {{ claim.paperId }}.lean</code>.</p>
            <p>For all five modules, run <code>lake env node check.mjs</code> in the prepared lean directory.</p>
        </details>
    </details>
</template>

<style scoped>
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
    font: 14px/1.55 system-ui, sans-serif;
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
    font: 13px/1.65 'Cascadia Mono', Consolas, monospace;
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
.paper-galaxy .lean-step p {
    color: var(--star-ink);
}
.paper-galaxy .lean-step .limits {
    color: var(--star-muted);
}
.paper-galaxy .lean-step button,
.paper-galaxy .lean-step summary {
    color: var(--star-accent);
}
</style>
