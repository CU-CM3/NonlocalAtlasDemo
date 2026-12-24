<script setup>
import { computed, inject, onBeforeUnmount, onMounted, ref, shallowRef } from 'vue';
import { studies, studyCommand } from '../numerical.js';
import { marks, numericalMark } from '../verification.js';
import { resultRowsKey } from '../result-search.js';
import { studySteps } from '../replications.js';

const { claim } = defineProps( { claim: { type: Object, required: true } } );
const data = inject( 'replications', null );
const memory = inject( 'replayReading', new Map() );
const id = claim.id;
const saved = memory.get( id );
const record = data?.results[ id ];
const spec = studies[ id ];
// The archive can still be inspected after a separate check failed. Grade
// the exact numerical row with all its evidence, as the matrix does.
const rows = inject( resultRowsKey, null );
const grade = computed( () => {
    const row = rows?.value.find( ( item ) => item.section === 'numerical' && item.claim.id === id );
    return row && numericalMark( row );
} );
const active = shallowRef( saved?.active || record?.run );
const open = ref( saved?.open ?? true );
const busy = ref( false );
const notice = ref( saved?.notice || '' );
const valueAt = ref( saved?.valueAt ?? 0 );
const highlighted = ref( saved?.highlighted ?? -1 );
const palette = [ '#0e5385', '#b34b09', '#137254', '#764aa3', '#a33265', '#295f6c' ];
const chart = ref( null );
const width = ref( 610 );
let observer;
onMounted( () => {
    if ( !chart.value || typeof ResizeObserver === 'undefined' ) return;
    observer = new ResizeObserver( ( [ entry ] ) => {
        if ( entry.contentRect.width > 0 )
            width.value = Math.max( 248, Math.min( 705, Math.round( entry.contentRect.width ) ) );
    } );
    observer.observe( chart.value );
} );

let leftView = false;
onBeforeUnmount( () => {
    leftView = true;
    observer?.disconnect();
    memory.set( id, {
        active: active.value,
        open: open.value,
        notice: busy.value ? '' : notice.value,
        valueAt: valueAt.value,
        highlighted: highlighted.value,
    } );
} );

function number( x, digits = 5 ) {
    if ( x === null ) return '—';
    if ( x === 0 ) return '0';
    const a = Math.abs( x );
    if ( a < 0.001 || a >= 1e5 ) return x.toExponential( digits - 1 );
    return String( Number( x.toPrecision( digits ) ) );
}

function agree( value, other ) {
    if ( value === other ) return true;
    if ( typeof value === 'number' && typeof other === 'number' )
        return Math.abs( value - other ) <= 2e-9 * Math.max( 1, Math.abs( other ) );
    return (
        Array.isArray( value ) &&
        Array.isArray( other ) &&
        value.length === other.length &&
        value.every( ( v, i ) => agree( v, other[ i ] ) )
    );
}

async function rerun( alternate ) {
    if ( busy.value ) return;
    busy.value = true;
    notice.value = 'Computing in this browser…';
    await new Promise( ( resolve ) => setTimeout( resolve, 25 ) );
    if ( leftView ) return;
    try {
        // Yield between batches on long trajectories so the reader remains usable.
        const steps = studySteps( id, alternate );
        let step = steps.next();
        while ( !step.done ) {
            const until = performance.now() + 15;
            while ( !step.done && performance.now() < until ) step = steps.next();
            if ( !step.done ) await new Promise( ( resolve ) => setTimeout( resolve, 0 ) );
            if ( leftView ) return;
        }
        const run = step.value;
        if (
            !alternate &&
            ( !agree( run.rows, record.run.rows ) || !agree( run.plot.points, record.run.plot.points ) )
        )
            throw new Error( 'Different result' );
        active.value = run;
        valueAt.value = 0;
        notice.value = alternate
            ? 'Exploration only. The saved run and badge are unchanged.'
            : 'Browser rerun agrees with the saved table and curves within tolerance.';
    } catch {
        active.value = record.run;
        valueAt.value = 0;
        notice.value = 'The local calculation did not pass its checks. Showing the saved run.';
    } finally {
        busy.value = false;
    }
}

function save( name, content, type ) {
    const url = URL.createObjectURL( new Blob( [ content ], { type } ) );
    const a = document.createElement( 'a' );
    a.href = url;
    a.download = name;
    a.click();
    setTimeout( () => URL.revokeObjectURL( url ), 1200 );
}

function csv( curve ) {
    const run = active.value;
    const labels = curve ? [ run.plot.x, ...run.plot.labels ] : run.columns;
    const values = curve ? run.plot.points : run.rows;
    const heading = labels.map( ( s ) => '"' + s.replaceAll( '"', '""' ) + '"' ).join( ',' );
    const mode = run.alternate ? '-exploration' : '-recorded';
    save(
        id + mode + ( curve ? '-curves' : '-table' ) + '.csv',
        [ heading, ...values.map( ( row ) => row.join( ',' ) ), '' ].join( '\r\n' ),
        'text/csv;charset=utf-8',
    );
}

const graph = computed( () => {
    const { labels, points, logX, logY, jump } = active.value.plot;
    const fx = ( x ) => ( logX ? Math.log10( x ) : x );
    const fy = ( y ) => ( logY ? Math.log10( y ) : y );
    const first = fx( points[ 0 ][ 0 ] ),
        last = fx( points.at( -1 )[ 0 ] );
    const values = points.flatMap( ( row ) => row.slice( 1 ).map( fy ) );
    let low = Math.min( ...values ),
        high = Math.max( ...values );
    const pad = ( high - low || 1 ) * 0.065;
    low -= pad;
    high += pad;
    const right = width.value - 29;
    const px = ( x ) => 64 + ( ( right - 64 ) * ( fx( x ) - first ) ) / ( last - first );
    const py = ( y ) => 191 - ( 172 * ( fy( y ) - low ) ) / ( high - low );
    const curves = labels.map( ( label, i ) => {
        let draw = false;
        const commands = [];
        for ( const row of points ) {
            if ( jump && i !== 0 && row[ 0 ] === 0 ) {
                draw = false;
                continue;
            }
            commands.push(
                ( draw ? 'L' : 'M' ) + px( row[ 0 ] ).toFixed( 2 ) + ' ' + py( row[ i + 1 ] ).toFixed( 2 ),
            );
            draw = true;
        }
        return { label, path: commands.join( ' ' ), color: palette[ i ] };
    } );
    const count =
        points.length <= 6 && width.value > 308
            ? points.length
            : Math.min( points.length, width.value < 360 ? 3 : 5 );
    const xticks = Array.from( { length: count }, ( _, i ) => {
        const j = Math.round( ( i * ( points.length - 1 ) ) / ( count - 1 ) );
        const value = points[ j ][ 0 ];
        return { x: px( value ), label: number( value, 3 ) };
    } );
    const yticks = [];
    if ( logY && high - low >= 1.9 ) {
        const skip = Math.max( 1, Math.ceil( ( high - low ) / 6 ) );
        for ( let level = Math.ceil( low ); level <= high; level += skip ) {
            const y = 10 ** level;
            yticks.push( { y: py( y ), label: number( y, 1 ) } );
        }
    } else {
        for ( let i = 0; i < 4; ++i ) {
            const v = low + ( ( high - low ) * i ) / 3;
            yticks.push( { y: 191 - ( 172 * i ) / 3, label: number( logY ? 10 ** v : v, 2 ) } );
        }
    }
    return {
        px,
        py,
        curves,
        xticks,
        yticks,
        right,
        zero: logY || low > 0 || high < 0 ? null : py( 0 ),
    };
} );
const point = computed( () => active.value.plot.points[ valueAt.value ] );
function pick( event ) {
    const svg = event.currentTarget;
    const pixel = new DOMPoint( event.clientX, event.clientY ).matrixTransform(
        svg.getScreenCTM().inverse(),
    ).x;
    const { points } = active.value.plot;
    let low = 0,
        high = points.length - 1;
    while ( low < high ) {
        const mid = Math.floor( ( low + high ) / 2 );
        const center = ( graph.value.px( points[ mid ][ 0 ] ) + graph.value.px( points[ mid + 1 ][ 0 ] ) ) / 2;
        if ( center < pixel ) low = mid + 1;
        else high = mid;
    }
    valueAt.value = low;
}
</script>

<template>
    <p v-if="!record" class="no-run" role="status">
        Numerical file unavailable or out of date. Reload to check this version.
    </p>
    <details
        v-else
        :open="open"
        class="study"
        :data-replay="id"
        :data-mode="active.alternate ? 'explore' : 'recorded'"
        @toggle="open = $event.currentTarget.open"
    >
        <summary>
            <span v-if="active.alternate" class="exploration">Exploration · ungraded</span>
            <span v-else-if="grade" class="check-tag" :data-check="grade">
                {{ marks[ grade ].label }}
            </span>
            <span v-else class="exploration">No verified numerical run</span>
            <span>
                {{ claim.number || 'Numerical comparison'
                }}{{ active.alternate ? ' · changed inputs' : ' · recorded run' }}
            </span>
        </summary>
        <p class="limits">{{ spec.scope }}</p>
        <div class="run-actions">
            <button type="button" :disabled="busy" @click="rerun( false )">
                {{ active.alternate ? 'Return to recorded run' : 'Run again' }}
            </button>
            <button type="button" :disabled="busy || active.alternate" @click="rerun( true )">
                {{ spec.alternative }}
            </button>
        </div>
        <p role="status" class="status">{{ notice }}</p>
        <div :aria-busy="busy" class="outputs">
            <div class="params">
                {{ active.alternate ? 'Exploration' : 'Recorded inputs' }} · {{ active.inputs }}
            </div>
            <strong class="headline">{{ active.headline }}</strong>
            <div class="scale">
                {{ active.plot.y }} vs {{ active.plot.x
                }}{{
                    active.plot.logX && active.plot.logY
                        ? ' · log–log'
                        : active.plot.logY
                          ? ' · log y'
                          : ''
                }}
            </div>
            <svg
                ref="chart"
                :viewBox="'0 0 ' + width + ' 226'"
                role="img"
                :aria-label="active.headline"
                @pointermove="pick"
                @click="pick"
            >
                <g v-for="tick in graph.yticks" :key="tick.label">
                    <path :d="'M64 ' + tick.y + 'H' + graph.right" stroke="#d7e3ed" />
                    <text x="55" :y="tick.y + 5" text-anchor="end">{{ tick.label }}</text>
                </g>
                <g v-for="tick in graph.xticks" :key="tick.x">
                    <text :x="tick.x" y="215" text-anchor="middle">{{ tick.label }}</text>
                </g>
                <path
                    v-if="graph.zero !== null"
                    :d="'M64 ' + graph.zero + 'H' + graph.right"
                    stroke="#7e90a1"
                />
                <path
                    :d="'M' + graph.px( point[ 0 ] ) + ' 19V191'"
                    stroke="#66829b"
                    stroke-dasharray="3 4"
                />
                <g
                    v-for="( curve, i ) in graph.curves"
                    :key="curve.label"
                    :opacity="highlighted < 0 || highlighted === i ? 1 : 0.15"
                >
                    <path
                        :d="curve.path"
                        fill="none"
                        :stroke="curve.color"
                        :stroke-width="highlighted === i ? 3.6 : 2.4"
                        :stroke-dasharray="active.plot.jump && i === 2 ? '4 6' : undefined"
                    />
                    <circle
                        :cx="graph.px( point[ 0 ] )"
                        :cy="graph.py( point[ i + 1 ] )"
                        r="4"
                        :fill="curve.color"
                    />
                </g>
            </svg>
            <label class="cursor">
                <span>{{ active.plot.x }} = {{ number( point[ 0 ] ) }}</span>
                <input
                    type="range"
                    min="0"
                    :max="active.plot.points.length - 1"
                    v-model.number="valueAt"
                    :aria-label="'Read a sample by ' + active.plot.x"
                    :aria-valuetext="number( point[ 0 ] )"
                />
            </label>
            <div class="legend" aria-label="Highlight a curve">
                <button
                    type="button"
                    v-for="( curve, i ) in graph.curves"
                    :key="curve.label"
                    :aria-pressed="highlighted === i"
                    @click="highlighted = highlighted === i ? -1 : i"
                >
                    <i :style="{ backgroundColor: curve.color }"></i>
                    {{ curve.label }} · {{ number( point[ i + 1 ] ) }}
                </button>
            </div>
        </div>
        <div
            class="scroll-table"
            tabindex="0"
            role="region"
            :aria-label="'Numeric values for ' + id"
        >
            <table>
                <thead>
                    <tr>
                        <th v-for="col in active.columns" :key="col" scope="col">{{ col }}</th>
                    </tr>
                </thead>
                <tbody>
                    <tr v-for="( row, i ) in active.rows" :key="i">
                        <td v-for="( value, j ) in row" :key="j">{{ number( value, 6 ) }}</td>
                    </tr>
                </tbody>
            </table>
        </div>
        <p class="limits">{{ active.method }}</p>
        <div class="run-actions">
            <button type="button" @click="csv( false )">Table CSV</button>
            <button type="button" @click="csv( true )">Curves CSV</button>
            <button
                type="button"
                @click="save( 'reproduce.mjs', data.source, 'text/javascript;charset=utf-8' )"
            >
                Save code
            </button>
        </div>
        <details class="run-details">
            <summary>Run offline and inspect source</summary>
            <p>{{ id }} · {{ record.edition }} · {{ record.locator }}</p>
            <p>
                Save the code, then run with Node.js 22.12 or newer. No extra packages are needed.
            </p>
            <code>{{ studyCommand( id ) }}{{ active.alternate ? ' --alternate' : '' }}</code>
            <p>
                For a browser rerun, compare each value to the recorded output with tolerance 2 ×
                10⁻⁹ times the larger of one and its absolute value.
            </p>
            <template v-if="record.figureCheck">
                <p>
                    To check the 1,072 plotted centers against the original drawing, save the Python
                    program and use your own copy of the cited PDF. Python 3.10 or newer is
                    sufficient. Only the original edition with the recorded SHA-256 is accepted.
                </p>
                <code>python check-figure.py paper.pdf</code>
                <div class="run-actions">
                    <button
                        type="button"
                        @click="
                            save( 'check-figure.py', record.figureCheck, 'text/plain;charset=utf-8' )
                        "
                    >
                        Save figure check
                    </button>
                </div>
                <p>Figure check SHA-256 · {{ record.figureCheckSha256 }}</p>
            </template>
            <p>Program SHA-256 · {{ data.sourceSha256 }}</p>
            <p>Record SHA-256 · {{ data.digest }}</p>
            <pre tabindex="0" aria-label="Numerical source"><code>{{ data.source }}</code></pre>
        </details>
    </details>
</template>

<style scoped>
.no-run {
    color: #485f71;
    font-size: 14px;
    margin-block: 14px;
}
.study {
    min-width: 0;
    max-width: 100%;
    margin: 14px 0;
    padding: 12px 14px;
    border: 1px solid #b4cddd;
    border-radius: 6px;
    background: #f5faff;
    color: #1f364b;
    text-align: left;
    font:
        14px/1.48 system-ui,
        sans-serif;
    font-variant-numeric: tabular-nums;
    overflow-wrap: anywhere;
    scroll-margin-top: 88px;
    container-type: inline-size;
}
.study summary,
.paper-galaxy .study summary {
    cursor: pointer;
    color: #1c496c;
    font-size: 13px;
    font-weight: 600;
}
.study summary span {
    margin-inline-end: 8px;
}
.study .limits,
.study .run-details p {
    margin: 10px 0;
    font: inherit;
    color: #364e63;
}
.study button {
    min-height: 32px;
    padding: 6px 10px;
    border: 1px solid #b4c8d8;
    border-radius: 5px;
    background: white;
    color: #1d5379;
    font:
        600 13px/1.35 system-ui,
        sans-serif;
    cursor: pointer;
}
.study button:disabled {
    opacity: 0.65;
    cursor: default;
}
.study button:hover:not(:disabled),
.study button[aria-pressed='true'] {
    color: #113552;
    background: #dfefff;
    border-color: #649aca;
}
.study .run-actions,
.study .legend {
    display: flex;
    gap: 6px;
    flex-wrap: wrap;
}
.study .status {
    font: inherit;
    font-size: 13px;
    color: #1c5781;
    margin: 9px 0 0;
}
.study .status:empty {
    display: none;
}
.study .outputs {
    color: #21374f;
    background: #fff;
    margin-block: 12px;
    border-radius: 6px;
    padding: 12px;
    border: 1px solid #dae6ee;
}
.study .params {
    font-size: 12px;
    color: #546a7d;
}
.study .headline {
    display: block;
    color: #153951;
    margin-block: 5px 12px;
    font-size: 16px;
    font-weight: 650;
}
.study .scale {
    color: #3c5972;
    font-size: 12px;
}
.study svg {
    display: block;
    inline-size: 100%;
    block-size: auto;
    margin: 3px 0;
    cursor: crosshair;
}
.study svg text {
    fill: #37546e;
    font:
        14px system-ui,
        sans-serif;
}
.study .cursor {
    display: flex;
    gap: 10px;
    align-items: center;
    font-size: 13px;
    flex-wrap: wrap;
}
.study .cursor input {
    min-width: 78px;
    flex: 1 0 84px;
    padding: 0;
    accent-color: #1d5780;
    max-width: 100%;
    margin: 0;
    cursor: pointer;
}
.study .legend {
    margin-top: 8px;
}
.study .legend button {
    font: inherit;
    font-size: 12px;
    border-color: #d5e0eb;
    min-height: 30px;
    padding: 5px 8px;
}
.study .legend i {
    display: inline-block;
    vertical-align: 1px;
    margin-right: 6px;
    inline-size: 12px;
    block-size: 3px;
}
.study .scroll-table {
    overflow: auto;
    max-width: 100%;
    border: 1px solid #d6e4ee;
    border-radius: 5px;
}
.study table {
    min-width: 100%;
    border-collapse: separate;
    border-spacing: 0;
    background: #fff;
    font: inherit;
    font-size: 13px;
}
.study th,
.study td {
    font: inherit;
    text-align: right;
    padding: 6px 9px;
    white-space: nowrap;
    border: none;
    border-bottom: 1px solid #e5edf3;
    color: #243e54;
}
.study th {
    background: #e3eef7;
    font-weight: 600;
}
.study tr > :first-child {
    background: #eaf3fb;
    font-weight: 600;
    position: sticky;
    left: 0;
}
.study .run-details {
    margin-top: 11px;
    font-size: 13px;
}
.study .run-details code {
    font-family: ui-monospace, monospace;
    color: #153b58;
}
.study .run-details pre {
    max-height: 340px;
    margin: 8px 0;
    overflow: auto;
    white-space: pre;
    padding: 10px;
    background: white;
    max-width: 100%;
}
.study :focus-visible {
    outline: 2px solid #246391;
    outline-offset: 2px;
}
@container (max-width: 400px) {
    .study .outputs {
        padding: 9px;
    }
    .study .headline {
        font-size: 14px;
    }
    .study svg text {
        font-size: 11px;
    }
    .study .limits,
    .study .run-details p {
        font-size: 13px;
    }
}
</style>
