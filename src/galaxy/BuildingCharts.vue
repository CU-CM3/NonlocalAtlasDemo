<script setup>
import { computed, ref, watch } from 'vue';
import { countLabel, sections } from './atlas.js';
import { coordinateLabel, hemisphereMaps, hemispherePanels } from './hemispheres.js';
import HemisphereDisc from './HemisphereDisc.vue';
import SavePlanetMap from './SavePlanetMap.vue';
import SectionDistances from './SectionDistances.vue';
import { sectionDistances } from './distances.js';
import { buttonCenters } from './mapContact.js';

const { planet, selection, landed, matrix } = defineProps( {
    planet: Object,
    selection: Object,
    landed: Boolean,
    matrix: Boolean,
} );
const emit = defineEmits( [ 'select', 'open', 'measure' ] );
// A visitor on the ground can first see where the buildings were in orbit.
const mode = ref( matrix ? 'matrix' : landed ? 'both' : 'rings' );
const both = computed( () => mode.value === 'both' );
const table = computed( () => sectionDistances( planet ) );
const center = computed( () => selection.from );
const current = computed( () => selection.rows[ selection.index ] );
const maps = computed( () => hemisphereMaps( planet ) );
const plots = computed( () => [ center.value, selection.to ].map( ( s ) => maps.value.plots.get( s ) ) );

const discs = ref( [] );
const diameter = ref( 0 );
watch(
    () => discs.value.find( ( el ) => !el.hasAttribute( 'data-hemisphere' ) ),
    ( chart, previous, cleanup ) => {
        diameter.value = 0;
        if ( !chart ) return;
        const observer = new ResizeObserver( ( [ entry ] ) => {
            diameter.value = entry.contentRect.width;
        } );
        observer.observe( chart );
        cleanup( () => observer.disconnect() );
    },
    { flush: 'post' },
);

// Keep one keyboard sequence in both projections, from the nearest to
// the farthest building. Only the positions on the page change.
const charts = computed( () => {
    if ( both.value ) return hemispherePanels( maps.value, selection );
    const markers = [ { site: center.value, x: 0, y: 0 }, ...selection.rows ].map( ( item, index ) => ( {
        ...item,
        index: index - 1,
    } ) );
    const scale = 90 / 192;
    // The rings encode the true angles. Separate the buttons on small
    // screens, then offset the printed codes back to their exact points.
    const width = diameter.value;
    if ( width && width < 351 ) {
        const points = markers.map( ( p ) => ( {
            x: width * ( 0.5 + scale * p.x ),
            y: width * ( 0.5 + scale * p.y ),
        } ) );
        const centers = buttonCenters( points, { width, height: width } );
        centers?.forEach( ( point, i ) => {
            markers[ i ].dx = point.x - points[ i ].x;
            markers[ i ].dy = point.y - points[ i ].y;
        } );
    }
    return [ { markers, scale } ];
} );

function offset( map, marker ) {
    const text = map.leaders?.get( marker );
    if ( !text ) return;
    const dx = ( text.x - marker.x ) * map.scale * 100;
    const dy = ( text.y - marker.y ) * map.scale * 100;
    return 'translate(' + dx + 'cqw,' + dy + 'cqw)';
}

function markerLabel( { site, pair } ) {
    if ( !pair ) return 'Open ' + site.code + ( landed ? ' in the grid' : ' on the globe' );
    return [
        site.code,
        site.building.label || sections[ site.section ],
        pair.angle.toFixed( 1 ) + '° from ' + center.value.code,
        site.statusLabel,
    ].join( ' · ' );
}
function step( event ) {
    if ( event.ctrlKey || event.altKey || event.metaKey || event.shiftKey ) return;
    const { rows, index } = selection;
    const last = rows.length - 1;
    const target = {
        Home: 0,
        End: last,
        ArrowRight: Math.min( last, index + 1 ),
        ArrowLeft: Math.max( 0, index - 1 ),
    }[ event.key ];
    if ( !Number.isInteger( target ) ) return;
    event.preventDefault();
    emit( 'select', target );
    const code = rows[ target ].site.code;
    event.currentTarget.querySelector( '[data-distance-site="' + code + '"]' ).focus();
}
</script>

<template>
    <div class="projection-switch" role="group" aria-label="Map projection">
        <button
            type="button"
            data-projection="rings"
            :aria-pressed="mode === 'rings'"
            @click="mode = 'rings'"
        >
            <svg
                viewBox="0 0 24 24"
                width="21"
                height="21"
                fill="none"
                stroke="currentColor"
                aria-hidden="true"
            >
                <circle cx="12" cy="12" r="10" />
                <circle cx="12" cy="12" r="5.7" />
                <circle cx="12" cy="12" r="1.5" fill="currentColor" />
                <path d="m12 12 8-6" />
            </svg>
            Distance rings
        </button>
        <button type="button" data-projection="both" :aria-pressed="both" @click="mode = 'both'">
            <svg
                viewBox="0 0 32 22"
                width="28"
                height="21"
                fill="none"
                stroke="currentColor"
                aria-hidden="true"
            >
                <circle cx="8" cy="11" r="7" />
                <circle cx="24" cy="11" r="7" />
                <path d="M1 11h30M8 4q-7 7 0 14m16-14q7 7 0 14" />
            </svg>
            Both sides
        </button>
        <button
            v-if="table"
            type="button"
            data-projection="matrix"
            aria-label="T × N · Theory and experiments"
            title="Compare theory with experiments and methods"
            :aria-pressed="mode === 'matrix'"
            @click="mode = 'matrix'"
        >
            T × N
        </button>
    </div>
    <div class="place-legend">
        <span>T · Theory</span>
        <span>N · Experiments and methods</span>
    </div>
    <SectionDistances
        v-if="mode === 'matrix'"
        :table="table"
        :selection="selection"
        @measure="( from, to ) => emit( 'measure', from, to )"
    />
    <div
        v-else
        class="projections"
        :class="{ 'both-sides': both }"
        role="group"
        @keydown="step"
        aria-description="Use the left and right arrows to select a building by distance. Home selects the nearest building. End selects the farthest."
        :aria-label="
            countLabel( planet.sites.length, 'building' ) + ' · Distances from ' + center.code
        "
    >
        <div v-for="map in charts" :key="map.face?.side || 0" class="map-face">
            <div v-if="map.face" class="viewpoint">
                <strong>{{ map.face.side > 0 ? 'Front · 0°' : 'Back · 180°' }}</strong>
                {{ countLabel( map.markers.length, 'building' ) }}
            </div>
            <div
                ref="discs"
                class="globe-chart"
                :data-hemisphere="map.face?.side"
                :class="{ dense: !both && selection.rows.length > 14 }"
            >
                <HemisphereDisc
                    v-if="map.face"
                    :face="map.face"
                    :surface="planet.surface"
                    :arc="map.route"
                    :leaders="map.leaders"
                />
                <svg
                    v-else
                    viewBox="-96 -96 192 192"
                    aria-hidden="true"
                    stroke-width=".42"
                    fill="none"
                >
                    <g stroke="#32536f">
                        <path
                            v-for="i in 6"
                            :key="i"
                            d="M-90 0H90"
                            :transform="'rotate(' + 30 * i + ')'"
                        />
                        <circle
                            v-for="i in 4"
                            :key="i"
                            :r="22.5 * i"
                            :stroke="i === 2 || i === 4 ? '#6397b8' : undefined"
                            :stroke-dasharray="i === 2 ? '2 1' : undefined"
                        />
                    </g>
                    <g stroke="#7ea8c4">
                        <path
                            v-for="i in 72"
                            :key="i"
                            :d="i % 6 ? 'M90 0h1.6' : 'M90 0h3.6'"
                            :transform="'rotate(' + i * 5 + ')'"
                        />
                    </g>
                    <circle
                        :r="( current.pair.angle * 90 ) / 180"
                        fill="#8cdfff"
                        fill-opacity=".08"
                        stroke="#8cdfff"
                        stroke-opacity=".87"
                        stroke-dasharray="1 1.8"
                    />
                    <line
                        :x2="current.x * 90"
                        :y2="current.y * 90"
                        stroke="#b6eeff"
                        stroke-width="1.13"
                    />
                </svg>
                <button
                    v-for="marker in map.markers"
                    :key="marker.site.code"
                    type="button"
                    :data-distance-site="marker.site.code"
                    :tabindex="!marker.pair || marker.site === selection.to ? 0 : -1"
                    :aria-pressed="marker.pair ? marker.site === selection.to : undefined"
                    :aria-label="markerLabel( marker )"
                    :aria-description="both ? coordinateLabel( marker ) : undefined"
                    :title="marker.site.textTitle + ' · ' + marker.site.statusLabel"
                    :style="{
                        left: 50 + marker.x * map.scale * 100 + '%',
                        top: 50 + marker.y * map.scale * 100 + '%',
                        '--tap-x': ( marker.dx || 0 ) + 'px',
                        '--tap-y': ( marker.dy || 0 ) + 'px',
                        '--signal': marker.site.signal.color,
                    }"
                    :class="{
                        origin: !marker.pair,
                        dish: marker.site.section === 'numerical',
                        short: marker.site.code.length < 3,
                    }"
                    @click="marker.pair ? emit( 'select', marker.index ) : emit( 'open', marker.site )"
                >
                    <span :style="{ transform: offset( map, marker ) }">{{ marker.site.code }}</span>
                </button>
            </div>
        </div>
    </div>
    <template v-if="both">
        <div class="coordinates">
            <span v-for="plot in plots" :key="plot.key" :data-coordinate="plot.key">
                <strong>{{ plot.key }}</strong>
                {{ coordinateLabel( plot ) }}
            </span>
        </div>
        <p>
            North is up. The front matches the initial view.
            <template v-if="charts[ 0 ].route?.rim">
                The white dots mark the same point on the route.
            </template>
        </p>
        <SavePlanetMap :planet="planet" :selection="selection" :charts="charts" />
    </template>
    <template v-else-if="mode === 'rings'">
        <div
            class="degree-scale"
            aria-hidden="true"
            :style="{ '--gap': current.pair.angle / 1.8 + '%' }"
        >
            <span v-for="n in [ 0, 45, 90, 135, 180 ]" :key="n">{{ n }}°</span>
        </div>
        <p>Each ring adds 45° from {{ center.code }}. Read distances from the center only.</p>
    </template>
</template>

<style scoped>
.place-legend {
    display: flex;
    gap: 6px 17px;
    flex-wrap: wrap;
    font-size: 12px;
    color: var(--star-muted);
    margin: 14px 0 0;
    justify-content: center;
}
.place-legend span::before {
    content: '';
    display: inline-block;
    width: 0.75em;
    height: 0.75em;
    margin-right: 6px;
    background: #becfe3;
    border-radius: 1px;
}
.place-legend span:last-child::before {
    border-radius: 50%;
}
.globe-chart {
    position: relative;
    aspect-ratio: 1;
    width: min(100%, max(292px, 100dvh - 379px));
    max-width: 450px;
    margin: 0 auto;
    container-type: inline-size;
}
.globe-chart svg {
    display: block;
    width: 100%;
    height: 100%;
}
.globe-chart button {
    --size: clamp(20px, 6.83cqw, 32px);
    display: grid;
    place-items: center;
    width: max(24px, var(--size));
    height: max(24px, var(--size));
    position: absolute;
    transform: translate(calc(-50% + var(--tap-x)), calc(-50% + var(--tap-y)));
    border-radius: 50%;
    padding: 0;
    border: none;
    background: transparent;
    color: var(--signal);
}
.globe-chart.dense button {
    --size: clamp(17px, 6.05cqw, 28px);
}
.globe-chart.dense button span {
    height: max(13px, 0.68 * var(--size));
    font-size: clamp(10px, 2.89cqw, 13px);
    letter-spacing: -0.04em;
}
.globe-chart.dense .short span {
    width: calc(0.87 * var(--size));
}
.globe-chart button span {
    display: grid;
    place-items: center;
    translate: calc(-1 * var(--tap-x)) calc(-1 * var(--tap-y));
    background-color: #04101f;
    border-radius: 19%;
    width: var(--size);
    height: calc(0.82 * var(--size));
    border: 1px solid var(--signal);
    font: 600 clamp(10px, 3cqw, 13px) var(--star-mono);
    box-shadow: 0 1px 4px #020911;
}
.globe-chart .dish span {
    border-radius: 50%;
    height: var(--size);
}
.globe-chart .origin span {
    color: #071321;
    background: var(--signal);
    border-color: white;
    box-shadow:
        0 0 0 2px #041425,
        0 0 0 3px #a5dcfa,
        0 0 14px #8cdfff73;
}
.globe-chart button[aria-pressed='true'] span {
    background: var(--signal);
    color: #071321;
    border-color: #fff;
    box-shadow:
        0 0 0 2px #0a1526,
        0 0 17px color-mix(in srgb, var(--signal) 58%, transparent);
}
.globe-chart button:is(:focus-visible, :hover) {
    z-index: 3;
}
.globe-chart button:is(:focus-visible, :hover) span {
    outline: 2px solid white;
    outline-offset: 2px;
}
.degree-scale {
    display: flex;
    justify-content: space-between;
    align-items: center;
    position: relative;
    max-width: 305px;
    gap: 5px;
    margin: 14px auto 0;
    color: var(--star-muted);
    font: 12px var(--star-mono);
}
.degree-scale::before {
    content: '';
    position: absolute;
    inset: -6px 4% auto;
    height: 2px;
    background: linear-gradient(90deg, var(--star-accent) var(--gap), #385672 var(--gap));
}
.degree-scale span {
    text-align: center;
    width: 30px;
}
@container (max-width: 335px) {
    .globe-chart.dense button span {
        font-family: system-ui, sans-serif;
        border-width: 0;
        outline: 1px solid var(--signal);
        outline-offset: -1px;
        letter-spacing: -0.055em;
    }
}
.projection-switch {
    display: flex;
    align-items: stretch;
    background: #061328;
    width: min(100%, 372px);
    margin: 14px auto 0;
    border-radius: 7px;
    border: 1px solid var(--star-edge);
    padding: 3px;
    gap: 4px;
}
.projection-switch button {
    display: flex;
    align-items: center;
    justify-content: center;
    gap: 8px;
    flex: 1;
    white-space: nowrap;
    min-height: 36px;
    color: var(--star-muted);
    font-size: 14px;
    font-weight: 550;
    border: 1px solid transparent;
    border-radius: 5px;
    padding: 5px 6px;
    background: transparent;
}
.projection-switch button[aria-pressed='true'] {
    color: #b3ebff;
    background: #133554;
    border-color: #275a80;
}
.projection-switch:has([data-projection='matrix']) button {
    flex: 1 0 auto;
}
.projection-switch [data-projection='matrix'] {
    font-family: var(--star-mono);
}
@media (max-width: 400px) {
    .projection-switch:has([data-projection='matrix']) svg {
        display: none;
    }
}
.projection-switch button:hover {
    color: white;
    background-color: #1c4567;
}
.projections.both-sides {
    display: grid;
    grid-template-columns: repeat(auto-fit, minmax(min(100%, 226px), 1fr));
    gap: 10px;
    margin-top: 17px;
}
.map-face {
    min-width: 0;
}
.viewpoint {
    display: flex;
    justify-content: center;
    gap: 12px;
    align-items: baseline;
    font-size: 13px;
    color: var(--star-muted);
}
.viewpoint strong {
    font-size: 14px;
    font-weight: 580;
    color: var(--star-ink);
}
.both-sides .globe-chart {
    width: 100%;
    max-width: 400px;
}
.both-sides .globe-chart button {
    --size: clamp(21px, 9cqw, 34px);
}
.both-sides .globe-chart button span {
    font-size: clamp(11px, 4cqw, 14px);
}
.both-sides .globe-chart .origin:not(:focus-visible, :hover) span {
    outline: 1px solid #87deff;
    outline-offset: 3px;
}
.coordinates {
    margin: 7px auto 0;
    gap: 8px 14px;
    display: flex;
    justify-content: center;
    flex-wrap: wrap;
    font: 13px var(--star-mono);
    color: var(--star-ink);
}
.coordinates span {
    background: #10273e;
    border-radius: 5px;
    padding: 8px 12px;
}
.coordinates strong {
    color: var(--star-accent);
    margin-right: 6px;
}
p {
    max-width: 448px;
    margin: 12px auto 0;
    text-align: center;
    font-size: 13px;
    color: var(--star-muted);
}
@media (max-width: 780px), (max-height: 548px) {
    .globe-chart {
        width: 100%;
    }
}
@media (max-width: 780px) {
    .globe-chart {
        max-width: 355px;
    }
}
@media (max-width: 420px) {
    .projection-switch button {
        gap: 5px;
        font-size: 13px;
    }
    .place-legend {
        font-size: 11px;
        column-gap: 9px;
    }
    p {
        font-size: 12px;
    }
}
@media (max-width: 365px) {
    .projection-switch button svg {
        display: none;
    }
}
@container (max-width: 278px) {
    .both-sides .globe-chart button span {
        font-family: system-ui, sans-serif;
        letter-spacing: -0.05em;
    }
    .both-sides .globe-chart button.short span {
        width: 20px;
    }
}
</style>
