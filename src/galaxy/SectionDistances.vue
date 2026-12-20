<script setup>
import { computed, nextTick, ref } from 'vue';
import { locationReason, oppositeSection } from './distances.js';
import { focusCell, moveInGrid } from './gridKeys.js';

const { table, selection } = defineProps( { table: Object, selection: Object } );
const emit = defineEmits( [ 'measure' ] );
const matrix = ref( null );
const nearest = computed( () => oppositeSection( selection ) );
const mixed = computed( () => selection.from.section !== selection.to.section );
const degrees = ( pair ) => pair.angle.toFixed( 1 ) + '°';
const code = ( pair ) => pair.a.code + '-' + pair.b.code;
const name = ( s ) =>
    [ s.code, s.building.label, s.textTitle, s.statusLabel ].filter( Boolean ).join( ' · ' );

function choose( pair ) {
    const { a, b } = pair;
    // Keep the center on the same kind of result, even if N is the row header.
    if ( a.section === selection.from.section ) emit( 'measure', a, b );
    else emit( 'measure', b, a );
}
async function closest() {
    const { pair } = nearest.value;
    choose( pair );
    await nextTick();
    if ( !matrix.value ) return;
    const cells = [ ...matrix.value.querySelectorAll( 'button' ) ];
    focusCell( cells.find( ( el ) => el.dataset.crossPair === code( pair ) ) );
}
function label( pair ) {
    const arrow = pair.direct.map( ( m ) => m.from.code + ' mentions ' + m.to.code ).join( ' · ' );
    return [ pair.a.code + ' × ' + pair.b.code, degrees( pair ), arrow || locationReason( pair ) ].join(
        ' · ',
    );
}
function shortReason( pair ) {
    if ( pair.direct.length ) return 'Text';
    if ( pair.listed ) return 'Link';
    if ( pair.section ) return '§ ' + pair.section;
    return pair.shared.length ? 'Words' : '—';
}
</script>

<template>
    <div class="distance-matrix" :class="{ single: table.columns.length === 1 }">
        <div class="matrix-heading">
            <span>Shorter bars mean smaller angles on the globe.</span>
            <button type="button" data-closest-opposite @click="closest">
                Nearest {{ nearest.site.section === 'theory' ? 'T' : 'N' }} to
                {{ selection.from.code }} · {{ nearest.site.code }}
                <b>{{ degrees( nearest.pair ) }}</b>
            </button>
        </div>
        <p v-if="!mixed" role="status">
            Both buildings are in one group. Select an angle to compare groups.
        </p>
        <div class="table-scroll">
            <table
                ref="matrix"
                @keydown="moveInGrid( $event, table.columns.length )"
                :style="{ '--columns': table.columns.length }"
                aria-label="Angles between theory and experiments in degrees"
            >
                <thead>
                    <tr>
                        <th scope="col" class="unit">0 – 180°</th>
                        <th
                            v-for="s in table.columns"
                            :key="s.code"
                            scope="col"
                            :title="name( s )"
                            :aria-label="name( s )"
                            :style="{ '--signal': s.signal.color }"
                        >
                            <strong>{{ s.signal.symbol }} {{ s.code }}</strong>
                            <span>{{ s.building.label }}</span>
                        </th>
                    </tr>
                </thead>
                <tbody>
                    <tr v-for="row in table.rows" :key="row.site.code">
                        <th
                            scope="row"
                            :title="name( row.site )"
                            :aria-label="name( row.site )"
                            :style="{ '--signal': row.site.signal.color }"
                        >
                            <strong>{{ row.site.signal.symbol }} {{ row.site.code }}</strong>
                            <span>{{ row.site.building.label }}</span>
                        </th>
                        <td v-for="pair in row.pairs" :key="code( pair )">
                            <button
                                type="button"
                                :aria-pressed="selection.pair === pair"
                                :data-cross-pair="code( pair )"
                                :aria-label="label( pair )"
                                :title="label( pair )"
                                @click="choose( pair )"
                            >
                                <i
                                    aria-hidden="true"
                                    :style="{ '--angle': pair.angle / 1.8 + '%' }"
                                ></i>
                                <b>{{ degrees( pair ) }}</b>
                                <span :class="{ direct: pair.direct.length }">
                                    <span class="full">{{ locationReason( pair ) }}</span>
                                    <span class="brief">{{ shortReason( pair ) }}</span>
                                </span>
                            </button>
                        </td>
                    </tr>
                </tbody>
            </table>
        </div>
        <p>
            Select an angle to inspect the pair. Text indicates a direct mention.
            <span class="dash-note">A dash means no match.</span>
            A short distance does not verify a result.
        </p>
    </div>
</template>

<style scoped>
.distance-matrix {
    container-type: inline-size;
    color: var(--star-muted);
    font-size: 13px;
}
.matrix-heading {
    display: flex;
    flex-wrap: wrap;
    justify-content: space-between;
    align-items: center;
    gap: 6px;
    margin: 12px 4px 8px;
}
.matrix-heading button {
    display: flex;
    align-items: center;
    gap: 7px;
    min-height: 34px;
    border: 1px solid #32506a;
    border-radius: 6px;
    background: #0d263d;
    color: var(--star-accent);
    padding: 5px 9px;
    font-size: 13px;
}
.matrix-heading button:hover {
    background: #174366;
}
p {
    line-height: 1.5;
    margin: 8px 4px;
}
.table-scroll {
    overflow-x: auto;
    padding: 2px;
}
table {
    width: 100%;
    min-width: calc(60px + var(--columns) * 61px);
    table-layout: fixed;
    border-collapse: separate;
    border-spacing: 4px;
}
th,
td {
    padding: 0;
    border: none;
    background: none;
    text-align: center;
    font-size: 13px;
    overflow-wrap: anywhere;
}
th {
    padding: 3px;
    vertical-align: middle;
    color: var(--star-muted);
    font-weight: 450;
}
.unit {
    width: 31%;
    font-family: var(--star-mono);
}
th strong {
    display: inline-block;
    color: var(--signal);
    white-space: nowrap;
    font: 600 13px/1.5 var(--star-mono);
}
th span {
    display: inline-block;
    margin-left: 9px;
}
tbody th,
.unit {
    text-align: left;
}
td button {
    display: grid;
    width: 100%;
    gap: 2px 9px;
    min-height: 52px;
    align-items: center;
    grid-template-columns: minmax(0, 1fr) auto;
    padding: 6px 9px;
    font-size: 12px;
    background: #0c2238;
    color: var(--star-muted);
    border: 1px solid #28455c;
    border-radius: 5px;
    scroll-margin-block: 8px;
}
td button:hover {
    background: #153550;
    border-color: #6291b1;
}
td button[aria-pressed='true'] {
    background: #134366;
    border-color: #8de0ff;
    color: #effbff;
}
td button > span {
    grid-column: 1 / -1;
}
.direct {
    color: #ffdb91;
    font-weight: 650;
}
.brief {
    display: none;
}
.dash-note {
    display: none;
}
td i {
    height: 5px;
    background: linear-gradient(to right, #9cdfff var(--angle), #3e566f var(--angle));
    border-radius: 2px;
}
b {
    color: var(--star-ink);
    font: 600 13px/1.5 var(--star-mono);
}
@container (min-width: 512px) {
    .single td button {
        grid-template-columns: minmax(0, 1fr) 64px 114px;
        min-height: 35px;
        padding-block: 5px;
    }
    .single td button > span {
        grid-column: auto;
    }
}
@container (max-width: 598px) {
    .unit {
        width: 27%;
    }
    th {
        font-size: 12px;
    }
    th span {
        display: block;
        margin: 0;
        text-wrap: balance;
        hyphens: auto;
    }
    td button {
        padding-inline: 5px;
        gap: 2px 5px;
    }
    .matrix-heading {
        font-size: 12px;
    }
}
@container (max-width: 448px) {
    .unit {
        width: 27%;
        font-size: 11px;
    }
    .single .unit {
        width: 39%;
    }
    th {
        padding: 2px 1px;
    }
    .distance-matrix:not(.single) .dash-note {
        display: inline;
    }
    td button {
        display: flex;
        flex-direction: column;
        justify-content: center;
        min-height: 56px;
        padding: 5px 3px;
        line-height: 1.25;
    }
    .single td button {
        display: grid;
        grid-template-columns: minmax(0, 1fr) auto;
        min-height: 46px;
        padding-inline: 7px;
    }
    td i {
        height: 3px;
        width: 100%;
    }
    td b,
    th strong {
        font-size: 12px;
    }
    .distance-matrix:not(.single) .full {
        display: none;
    }
    .distance-matrix:not(.single) .brief {
        display: inline;
    }
}
</style>
