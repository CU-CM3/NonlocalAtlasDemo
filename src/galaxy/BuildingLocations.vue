<script setup>
import { computed, ref, shallowRef } from 'vue';
import { rich } from '../reading.js';
import { sections } from './atlas.js';
import { initialComparison, locationReason, measurement } from './distances.js';
import { distancePath, planetPath } from './location.js';
import MapIcon from './MapIcon.vue';
import BuildingCharts from './BuildingCharts.vue';
import BuildingIcon from './BuildingIcon.vue';
import LocationSources from './LocationSources.vue';
import PairTools from './PairTools.vue';

const { planet, site, other, measure, landed, atlas, matrix } = defineProps( {
    planet: Object,
    site: Object,
    other: Object,
    measure: Object,
    landed: Boolean,
    atlas: Object,
    matrix: Boolean,
} );
const emit = defineEmits( [ 'visit', 'locations', 'open' ] );
// A chart keeps its own selection until the reader takes it to the globe.
// In the side panel, the address controls the two buildings and the angle.
const start = matrix && initialComparison( planet, site );
const local = shallowRef( measure || start || measurement( planet, site, other ) );
const selection = computed( () => measure || local.value );
const center = computed( () => selection.value.from );
const index = computed( () => selection.value.index );
const rows = computed( () => selection.value.rows );
const current = computed( () => rows.value[ index.value ] );
const info = ref( null );
const chart = ref( null );
const second = ref( null );
const why = computed( () => locationReason( current.value.pair ) );
function readPair() {
    second.value.focus( { preventScroll: true } );
    info.value.scrollIntoView( { block: 'start' } );
}
function showChart() {
    const plot =
        chart.value.querySelector(
            '[data-cross-pair][aria-pressed=true], [data-distance-site][aria-pressed=true]',
        ) || chart.value.querySelector( '[data-closest-opposite]' );
    plot?.focus( { preventScroll: true } );
    plot?.scrollIntoView( { block: 'center' } );
}
function select( i ) {
    change( center.value, rows.value[ i ].site );
}
function change( from, to ) {
    const next = measurement( planet, from, to );
    if ( !next ) return;
    if ( measure ) return emit( 'visit', distancePath( planet, next.from, next.to, landed ) );
    local.value = next;
    if ( info.value ) info.value.scrollTop = 0;
}
function anchor( building, keep = false ) {
    change( building, keep ? center.value : undefined );
}
function open( row ) {
    emit( 'visit', planetPath( planet, row, landed ) );
}
function label( row ) {
    return row.code + ' · ' + ( row.building.label || sections[ row.section ] );
}
const degrees = ( pair ) => pair.angle.toFixed( 1 ) + '°';
</script>

<template>
    <!-- Keep the reading shortcut above the scroll area. A sticky button
         inside the table can cover another cell as the reader tabs to it. -->
    <button
        v-if="!measure"
        class="mobile-pair"
        type="button"
        aria-label="Read about this pair"
        @click="readPair"
    >
        {{ center.code }} · {{ current.site.code }}
        <strong>{{ degrees( current.pair ) }}</strong>
        <span>{{ why }}</span>
        <MapIcon name="next" />
    </button>
    <div
        class="locations"
        :class="{ reading: measure }"
        :data-center-code="center.code"
        :data-distance-panel="measure ? planet.id : undefined"
    >
        <section class="polar" ref="chart">
            <label>
                Measure from
                <select
                    aria-label="Center building"
                    :value="center.code"
                    :title="center.textTitle"
                    :autofocus="!measure"
                    @change="anchor( planet.sites[ $event.target.selectedIndex ] )"
                >
                    <option v-for="item in planet.sites" :key="item.code" :value="item.code">
                        {{ label( item ) }}{{ item === center ? '' : ' · ' + item.textTitle }}
                    </option>
                </select>
            </label>
            <BuildingCharts
                v-if="!measure"
                :planet="planet"
                :selection="selection"
                :landed="landed"
                :matrix="!!start"
                @select="select"
                @measure="change"
                @open="open"
            />
        </section>
        <section class="location-info" ref="info" aria-label="Selected pair">
            <button
                v-if="!measure"
                class="return-chart"
                type="button"
                data-return-chart
                @click="showChart"
            >
                <MapIcon name="expand" />
                Back to chart
            </button>
            <label>
                {{ measure ? 'Measure to' : 'Distance from ' + center.code }}
                <select
                    ref="second"
                    aria-label="Second building by distance"
                    :value="current.site.code"
                    :title="current.site.textTitle"
                    @change="select( $event.target.selectedIndex )"
                >
                    <option v-for="row in rows" :key="row.site.code" :value="row.site.code">
                        {{ row.site.code }} · {{ degrees( row.pair ) }} ·
                        {{
                            row === current
                                ? row.site.building.label || sections[ row.site.section ]
                                : row.site.textTitle
                        }}
                    </option>
                </select>
            </label>
            <div class="separation">
                <button
                    class="icon-button"
                    type="button"
                    aria-label="Previous pair"
                    :disabled="index === 0"
                    @click="select( index - 1 )"
                >
                    <MapIcon name="previous" />
                </button>
                <output aria-live="polite" :data-distance-code="current.site.code">
                    {{ center.code }} · {{ current.site.code }}
                    <strong>{{ degrees( current.pair ) }}</strong>
                    <small>{{ index + 1 }} / {{ rows.length }}</small>
                </output>
                <button
                    class="icon-button"
                    type="button"
                    aria-label="Next pair"
                    :disabled="index === rows.length - 1"
                    @click="select( index + 1 )"
                >
                    <MapIcon name="next" />
                </button>
            </div>
            <template v-if="!measure">
                <p v-if="landed" class="where-measured">
                    The angle gives the distance on the globe. The grid groups results by type.
                </p>
                <div class="pair-actions">
                    <button
                        v-if="landed"
                        type="button"
                        class="action"
                        data-ground-pair
                        @click="emit( 'visit', distancePath( planet, center, current.site, true ) )"
                    >
                        <MapIcon name="land" />
                        Show in grid
                    </button>
                    <button
                        type="button"
                        class="action"
                        :class="{ secondary: landed }"
                        data-measure-pair
                        @click="emit( 'visit', distancePath( planet, center, current.site ) )"
                    >
                        <MapIcon name="orbit" />
                        {{ landed ? 'Show in orbit' : 'Show both on the globe' }}
                    </button>
                </div>
            </template>
            <template v-else>
                <p class="where-measured">
                    {{
                        landed
                            ? 'The grid groups buildings by type. The angle applies to their positions on the globe.'
                            : 'The arc follows the shorter route on the globe. Only these two buildings are in view.'
                    }}
                </p>
                <PairTools
                    :from="center"
                    :to="current.site"
                    chart
                    @locate="emit( 'locations' )"
                    @open="( href, trigger ) => emit( 'open', href, trigger )"
                />
            </template>
            <button
                v-for="result in [ center, current.site ]"
                :key="result.code"
                class="mapped-building"
                type="button"
                :data-open-location="result.code"
                :style="{ '--signal': result.signal.color }"
                @click="open( result )"
            >
                <BuildingIcon
                    :section="result.section"
                    :theorem="result.building.shape === 'tower'"
                    :design="result.building.design"
                />
                <span>
                    <strong>
                        {{ result.signal.symbol }} {{ label( result ) }} · {{ result.statusLabel }}
                    </strong>
                    <span v-html="rich( result.claim.title )"></span>
                </span>
                <MapIcon name="next" />
            </button>
            <div class="location-actions">
                <button
                    class="action secondary"
                    data-recenter
                    type="button"
                    @click="anchor( current.site, true )"
                >
                    <MapIcon name="focus" />
                    {{ measure ? 'Swap buildings' : 'Center on ' + current.site.code }}
                </button>
                <button
                    v-if="!measure"
                    class="action"
                    type="button"
                    :data-orbit-jump="!landed || undefined"
                    :data-ground-jump="landed || undefined"
                    @click="open( current.site )"
                >
                    Open {{ current.site.code }}
                    <MapIcon :name="landed ? 'land' : 'orbit'" />
                </button>
                <button v-else class="action secondary" type="button" data-view-all @click="open()">
                    All buildings
                    <MapIcon :name="landed ? 'land' : 'orbit'" />
                </button>
            </div>
            <LocationSources
                :key="center.code + current.site.code"
                :planet="planet"
                :atlas="atlas"
                :pair="current.pair"
                :center="center"
                :landed="landed"
                @visit="emit( 'visit', $event )"
            />
        </section>
    </div>
</template>

<style scoped>
.locations {
    border-top: 1px solid var(--star-edge);
    flex: 1;
    display: grid;
    grid-template-columns: minmax(0, 1.08fr) minmax(0, 1fr);
    min-height: 0;
    font-size: 14px;
    line-height: 1.42;
}
@media (min-width: 781px) {
    .locations:has(.both-sides, .distance-matrix) {
        grid-template-columns: minmax(0, 1.72fr) minmax(320px, 1fr);
    }
    .locations:has(.both-sides, .distance-matrix) .polar {
        padding-inline: 12px;
    }
}
.polar,
.location-info {
    padding: 17px 22px;
    overflow-y: auto;
    overscroll-behavior: contain;
    scrollbar-width: thin;
    scrollbar-color: #38566e transparent;
}
.locations label {
    display: grid;
    gap: 6px;
    color: var(--star-muted);
    font-size: 13px;
    font-weight: 550;
}
.locations select {
    width: 100%;
    min-width: 0;
    min-height: 39px;
    border-radius: 6px;
    background: #10263c;
    border: 1px solid var(--star-edge);
    padding: 4px 9px;
    text-overflow: ellipsis;
    color: var(--star-ink);
    font-size: 14px;
    font-weight: 500;
}
.polar {
    background: radial-gradient(ellipse at 50% 50%, #133552, #061426 65%, #05101c);
}
.mobile-pair,
.return-chart {
    display: none;
}
.separation,
.separation output {
    display: flex;
    justify-content: space-between;
    align-items: center;
    font: 600 14px var(--star-mono);
}
.separation {
    margin: 15px 0;
}
.separation output {
    gap: clamp(6px, 1.1vw, 16px);
}
.separation strong {
    font-size: clamp(18px, 2.3vw, 24px);
    color: var(--star-accent);
}
.separation small {
    font-size: 12px;
    color: var(--star-muted);
}
.mapped-building {
    width: 100%;
    display: grid;
    grid-template-columns: 46px minmax(0, 1fr) 18px;
    text-align: left;
    align-items: center;
    gap: 10px;
    background: #0b1c30;
    color: var(--star-ink);
    border: 1px solid var(--star-edge);
    border-left: 2px solid var(--signal);
    border-radius: 6px;
    margin-block: 8px;
    padding: 11px 9px;
}
.mapped-building:hover {
    border-color: var(--signal);
    background: #0f2842;
}
.mapped-building > svg {
    color: var(--signal);
    max-width: 100%;
}
.mapped-building strong {
    display: block;
    color: var(--signal);
    margin-bottom: 5px;
    font-size: 13px;
    font-weight: 580;
}
.mapped-building span span {
    display: block;
    font-size: 14px;
    line-height: 1.4;
    overflow-wrap: anywhere;
    overflow-x: auto;
}
.location-actions {
    display: flex;
    flex-wrap: wrap;
    gap: 8px;
    margin-top: 14px;
}
.location-actions button {
    flex: 1 0 auto;
    min-height: 38px;
}
@media (max-width: 780px), (max-height: 548px) {
    .locations {
        overflow-y: auto;
        overscroll-behavior: contain;
        scrollbar-width: thin;
    }
    .location-info,
    .polar {
        overflow: visible;
        padding: 14px 15px;
    }
}
@media (max-width: 780px) {
    .locations {
        grid-template-columns: minmax(0, 1fr);
    }
    .return-chart {
        display: flex;
        align-items: center;
        color: var(--star-accent);
        padding: 5px 0;
        gap: 5px;
        font-size: 14px;
        min-height: 36px;
        margin-bottom: 7px;
        border: none;
        background: transparent;
    }
    .mobile-pair {
        display: flex;
        align-items: center;
        justify-content: center;
        gap: 9px;
        margin: 0 auto 9px;
        width: calc(100% - 20px);
        flex: none;
        font-size: 14px;
        padding: 6px;
        border: 1px solid var(--star-edge);
        background: #14314a;
        color: var(--star-ink);
        border-radius: 6px;
    }
    .mobile-pair span {
        font-size: 13px;
        color: var(--star-accent);
    }
    .mobile-pair svg {
        transform: rotate(90deg);
        width: 15px;
    }
    .mobile-pair strong {
        color: var(--star-accent);
        font: 600 17px var(--star-mono);
    }
}
@media (min-width: 781px) and (max-height: 548px) {
    .locations:has(.distance-matrix) {
        overflow-y: hidden;
        grid-template-rows: minmax(0, 1fr);
    }
    .locations:has(.distance-matrix) :is(.polar, .location-info) {
        overflow-y: auto;
    }
}
@media (max-width: 420px) {
    .polar {
        padding-inline: 9px;
    }
    .mobile-pair {
        gap: 7px;
        font-size: 13px;
    }
    .mobile-pair span {
        font-size: 12px;
    }
    .locations select {
        font-size: 13px;
    }
    .mapped-building {
        grid-template-columns: 36px minmax(0, 1fr) 15px;
        gap: 5px;
        padding: 7px;
    }
    .location-actions button {
        font-size: 13px;
        padding: 4px 7px;
    }
}
.pair-actions {
    display: flex;
    flex-wrap: wrap;
    gap: 7px;
    margin-bottom: 12px;
}
.pair-actions button.action {
    flex: 1 0 auto;
    padding: 7px 9px;
    min-height: 40px;
    margin: 0;
}
.locations.reading {
    display: block;
    overflow: visible;
    border-top: 0;
}
.reading .polar,
.reading .location-info {
    padding: 2px 0 8px;
    overflow: visible;
    background: none;
}
.reading .separation {
    margin: 10px 0;
}
.where-measured {
    color: var(--star-muted);
    font-size: 13px;
    margin: 8px 0 12px;
}
@container galaxy-rail (width < 336px) {
    .reading .separation output {
        gap: 6px;
    }
    .reading .mapped-building {
        grid-template-columns: 32px minmax(0, 1fr) 14px;
        gap: 5px;
        padding: 7px;
    }
    .reading .location-actions button {
        font-size: 13px;
        padding: 5px;
    }
}
@container galaxy-rail (width < 294px) {
    .reading .separation small {
        display: none;
    }
    .reading .separation strong {
        font-size: 16px;
    }
    .reading .separation output {
        font-size: 12px;
    }
    .reading .mapped-building {
        grid-template-columns: minmax(0, 1fr) 14px;
    }
    .reading .mapped-building > svg:first-child {
        display: none;
    }
}
</style>
