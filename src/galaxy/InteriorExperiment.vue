<script setup>
import { computed, ref, useId } from 'vue';
import { pointCounts } from '../experiment.js';
import { downloadJson } from '../download.js';
import { rich } from '../reading.js';
import { errorScale, plotErrors, runInterior } from './interior.js';
import MapIcon from './MapIcon.vue';

const { site, inline } = defineProps( { site: Object, inline: Boolean } );
const m = ref( 8 );
const run = computed( () => runInterior( site, m.value ) );
const chart = computed( () => plotErrors( run.value ) );
const step = ref( run.value.corrected.length - 1 );
const radii = useId();
const methods = { corrected: 'Corrected', uncorrected: 'Uncorrected' };
const instructions = rich(
    String.raw`Compare two midpoint rules at $x=1/2$. Each step halves the interaction radius $\delta$. Select a radius to compare the errors.`,
);
const model = rich(
    String.raw`The test uses $u(x)=\sin(\pi x)$. It compares the operator with $-u''(1/2)=\pi^2$. The kernel is constant inside the radius.`,
);
const selected = computed( () => run.value.corrected[ step.value ] );
const factor = computed( () =>
    ( run.value.uncorrected[ step.value ].error / selected.value.error ).toPrecision( 4 ),
);
function download() {
    downloadJson( 'atlas-' + site.claim.paperId + '-interior-m' + m.value + '.json', run.value );
}
</script>

<template>
    <div class="interior-test" :class="{ inline }" :tabindex="inline ? undefined : 0">
        <div class="experiment-controls">
            <span class="section-tag">
                {{ site.claim.paperId }} · {{ site.code }} · v{{ site.claim.version }}
            </span>
            <label>
                Points per side
                <select v-model="m" :autofocus="!inline">
                    <option v-for="n in pointCounts" :key="n" :value="n">{{ n }}</option>
                </select>
            </label>
        </div>
        <p class="subtle" role="status">{{ run.scopeNote }}</p>
        <p v-html="instructions"></p>
        <div class="chart-heading">
            <strong>Absolute error</strong>
            <span>Logarithmic scale</span>
        </div>
        <div class="error-graph" role="radiogroup" aria-label="Interaction radius">
            <div
                class="grid"
                v-for="( tick, i ) in errorScale"
                :key="tick"
                aria-hidden="true"
                :style="{ top: ( 100 * i ) / ( errorScale.length - 1 ) + '%' }"
            >
                <span>{{ tick }}</span>
            </div>
            <svg aria-hidden="true" viewBox="0 0 100 100" preserveAspectRatio="none">
                <polyline
                    v-for="line in chart.paths"
                    :key="line.name"
                    :class="line.name"
                    :points="line.positions"
                    vector-effect="non-scaling-stroke"
                />
            </svg>
            <label
                v-for="( point, i ) in chart.points"
                :key="i"
                :class="{ chosen: i === step }"
                :data-radius="point.radius"
            >
                <input
                    type="radio"
                    :name="radii"
                    :value="i"
                    v-model="step"
                    :aria-label="'Radius ' + point.radius"
                />
                <span aria-hidden="true">{{ point.radius }}</span>
                <i class="dot uncorrected" :style="{ top: point.uncorrected + '%' }"></i>
                <i class="dot corrected" :style="{ top: point.corrected + '%' }"></i>
            </label>
        </div>
        <table>
            <caption>
                Radius
                <i>δ</i>
                = {{ chart.points[ step ].radius }} ({{ selected.delta }})
            </caption>
            <thead>
                <tr>
                    <th scope="col">Midpoint rule</th>
                    <th scope="col">Error</th>
                    <th scope="col">Order</th>
                </tr>
            </thead>
            <tbody>
                <tr v-for="( name, key ) in methods" :key="key" :data-method="key">
                    <th scope="row">
                        <i class="dot" :class="key" aria-hidden="true"></i>
                        {{ name }}
                    </th>
                    <td>{{ run[ key ][ step ].error.toExponential( 3 ) }}</td>
                    <td>{{ run[ key ][ step ].rate?.toFixed( 2 ) ?? '—' }}</td>
                </tr>
            </tbody>
        </table>
        <p role="status">
            At this radius, the uncorrected error is {{ factor }} times the corrected error.
            <span class="sr-only">
                {{ m }} points per side. Corrected error {{ selected.error.toExponential( 3 ) }}.
                Uncorrected error {{ run.uncorrected[ step ].error.toExponential( 3 ) }}.
            </span>
        </p>
        <details>
            <summary>Calculation and scope</summary>
            <p v-html="model"></p>
            <p>
                The correction divides the midpoint sum by its discrete second moment. The order is
                log₂(previous error / current error). The first radius has no previous error.
            </p>
            <p>{{ run.locator }} {{ run.scope }}</p>
        </details>
        <p class="subtle">
            Your calculations run in this browser. Changing the grid leaves the recorded check
            unchanged.
        </p>
        <button type="button" class="action secondary" @click="download">
            <MapIcon name="download" />
            Download both series (JSON)
        </button>
    </div>
</template>

<style scoped>
.interior-test {
    --raw: #ffc078;
    --adjusted: #80daff;
    --axis: 53px;
    --tick: 12px;
    min-height: 0;
    overflow-y: auto;
    padding: 7px 20px 20px;
    overscroll-behavior: contain;
    font-size: 14px;
    line-height: 1.5;
}
.interior-test:focus-visible {
    outline-offset: -3px;
}
.interior-test p {
    margin: 12px 0;
}
.experiment-controls,
.experiment-controls label,
.chart-heading {
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 8px;
    flex-wrap: wrap;
    font-size: 13px;
}
.experiment-controls select {
    color: var(--star-ink);
    border-color: #3a5871;
    background: #10263d;
    min-height: 36px;
    min-width: 60px;
    padding: 6px 9px;
}
.chart-heading span,
summary {
    color: var(--star-accent);
}
.error-graph {
    display: flex;
    white-space: nowrap;
    height: clamp(132px, 23dvh, 204px);
    position: relative;
    margin: 17px 0 40px var(--axis);
    font: var(--tick) / 1.3 var(--star-mono);
    color: var(--star-muted);
    background: #050e1b;
}
.error-graph svg {
    position: absolute;
    inset: 0;
    width: 100%;
    height: 100%;
    fill: none;
    stroke-width: 2;
    pointer-events: none;
}
polyline.corrected {
    stroke: var(--adjusted);
}
polyline.uncorrected {
    stroke: var(--raw);
    stroke-dasharray: 6 4;
}
.grid {
    position: absolute;
    width: 100%;
    border-top: 1px solid var(--star-edge);
}
.grid span {
    position: absolute;
    right: calc(100% + 8px);
    transform: translateY(-50%);
}
.error-graph label {
    flex: 1;
    position: relative;
    min-width: 0;
    cursor: pointer;
}
.error-graph label:hover,
.error-graph label.chosen {
    background: #92d9ff14;
    color: var(--star-accent);
}
.error-graph label.chosen {
    box-shadow: inset 0 -2px var(--star-accent);
}
.error-graph input {
    position: absolute;
    z-index: 1;
    inset: -3px 0 auto;
    height: calc(100% + 31px);
    width: 100%;
    margin: 0;
    cursor: pointer;
    opacity: 0;
}
.error-graph label:has(:focus-visible) {
    outline: 2px solid var(--focus);
    outline-offset: -2px;
}
.error-graph label span {
    position: absolute;
    left: 50%;
    top: calc(100% + 8px);
    transform: translateX(-50%);
}
.dot {
    display: inline-block;
    width: 10px;
    height: 10px;
}
.error-graph .dot {
    position: absolute;
    left: 50%;
    transform: translate(-50%, -50%);
}
.dot.corrected {
    background: var(--adjusted);
    border-radius: 50%;
    box-shadow: 0 0 6px #68cbf77a;
}
.dot.uncorrected {
    border: 2px solid var(--raw);
    background: #071524;
}
.error-graph .dot.corrected {
    width: 7px;
    height: 7px;
}
.error-graph .dot.uncorrected {
    width: 13px;
    height: 13px;
}
table {
    width: 100%;
    border-collapse: collapse;
    font-size: 13px;
}
caption {
    text-align: left;
    color: var(--star-accent);
    padding: 5px 0;
}
td,
th {
    padding: 6px 0;
    border-bottom: 1px solid var(--star-edge);
    text-align: right;
}
th:first-child {
    text-align: left;
}
td {
    font: 13px var(--star-mono);
}
th .dot {
    margin-right: 8px;
}
summary {
    cursor: pointer;
    padding: 5px 0;
}
button.action {
    width: 100%;
}
.interior-test.inline {
    --star-ink: #1c312b;
    --star-accent: var(--green);
    --star-muted: var(--muted);
    --star-edge: var(--line);
    --star-mono: ui-monospace, monospace;
    --focus: #184872;
    --adjusted: #075d87;
    --raw: #9b500d;
    --axis: 48px;
    --tick: 11px;
    overflow: visible;
    padding: 12px 0 4px;
    color: var(--star-ink);
}
.inline .section-tag {
    font: 600 12px var(--star-mono);
    color: var(--green);
}
.inline select {
    font-size: 16px;
    border-color: #b4c7bc;
    background: white;
}
.inline .error-graph,
.inline .dot.uncorrected {
    background: white;
}
.inline .error-graph label:is(:hover, .chosen) {
    background: #20644714;
}
.inline .dot.corrected {
    box-shadow: none;
}
.inline .subtle {
    color: var(--muted);
    font-size: 13px;
}
.inline .action {
    display: flex;
    gap: 6px;
    align-items: center;
    justify-content: center;
    color: var(--green);
    padding: 8px 4px;
    min-height: 40px;
    font-size: 14px;
}
@media (max-width: 425px) {
    .interior-test {
        --tick: 11px;
        --axis: 46px;
        padding: 7px 11px 15px;
    }
    .section-tag {
        font-size: 10px;
        letter-spacing: 0.04em;
    }
    .experiment-controls label {
        font-size: 12px;
    }
}
</style>
