<script setup>
import { computed, onBeforeUnmount, onMounted, ref } from 'vue';
import { countLabel } from './atlas.js';
import { publicationRange } from './timeline.js';
import MapIcon from './MapIcon.vue';

const { timeline } = defineProps( { timeline: Object } );
const emit = defineEmits( [ 'year', 'preview' ] );
const playing = ref( false );
const hover = ref( null );
const previous = computed( () => timeline.series.findLast( ( row ) => row.year < timeline.year ) );
const following = computed( () => timeline.series.find( ( row ) => row.year > timeline.year ) );
const peak = computed( () => Math.max( 1, ...timeline.series.map( ( row ) => row.count ) ) );
const range = computed( ( previous ) => publicationRange( timeline, previous ) );
const span = computed( () => range.value.end - range.value.start );
function description( year ) {
    const row = timeline.series.find( ( item ) => item.year === year );
    return year + ' · ' + countLabel( row?.count || 0, 'paper' );
}
function offset( year ) {
    return span.value ? ( year - range.value.start ) / span.value : 0.5;
}
function point( event ) {
    const rect = event.currentTarget.getBoundingClientRect();
    const fraction = ( event.clientX - rect.x - 8 ) / Math.max( 1, rect.width - 16 );
    hover.value = range.value.start + Math.round( Math.max( 0, Math.min( 1, fraction ) ) * span.value );
}
let timer;
function pause() {
    const active = playing.value;
    clearTimeout( timer );
    playing.value = false;
    return active;
}
function select( year ) {
    pause();
    emit( 'year', year );
}
function release( event ) {
    // Mobile WebKit can emit input and pointerup without a change event on tap.
    if ( event.pointerType === 'touch' ) {
        hover.value = null;
        select( event.target.valueAsNumber );
    }
}
function advance() {
    const next = following.value;
    if ( !next || document.hidden || !playing.value ) return pause();
    emit( 'year', next.year );
    if ( next === timeline.series.at( -1 ) ) pause();
    else timer = setTimeout( advance, 1800 );
}
function play() {
    if ( pause() || document.hidden ) return;
    if ( !following.value ) emit( 'year', timeline.series[ 0 ].year );
    playing.value = true;
    timer = setTimeout( advance, 1800 );
}
function visibility() {
    if ( document.hidden ) pause();
}
onMounted( () => document.addEventListener( 'visibilitychange', visibility ) );
onBeforeUnmount( () => {
    document.removeEventListener( 'visibilitychange', visibility );
    pause();
} );
defineExpose( { pause } );
</script>

<template>
    <div class="year-strip" role="group" aria-label="Publication timeline">
        <div class="year-transport">
            <button
                type="button"
                aria-label="Previous publication year"
                title="Previous publication year"
                :disabled="!previous"
                @click="select( previous.year )"
            >
                <MapIcon name="previous" />
            </button>
            <button
                type="button"
                class="play"
                :aria-label="playing ? 'Pause timeline' : 'Play timeline'"
                :title="playing ? 'Pause timeline' : 'Play timeline'"
                :disabled="timeline.series.length < 2"
                @click="play"
            >
                <MapIcon :name="playing ? 'pause' : 'play'" />
            </button>
            <button
                type="button"
                aria-label="Next publication year"
                title="Next publication year"
                :disabled="!following"
                @click="select( following.year )"
            >
                <MapIcon name="next" />
            </button>
        </div>
        <output aria-live="off">{{ timeline.year }}</output>
        <span class="year-limit" v-if="span">{{ range.start }}</span>
        <div class="year-range">
            <div class="year-bars" aria-hidden="true">
                <span
                    v-for="bar in timeline.series"
                    :key="bar.year"
                    :data-published="bar.year"
                    :data-count="bar.count"
                    :class="{ past: bar.year < timeline.year, active: bar.year === timeline.year }"
                    :style="{
                        left: offset( bar.year ) * 100 + '%',
                        width: Math.min( 6, 75 / ( span + 1 ) ) + '%',
                        height: ( 100 * bar.count ) / peak + '%',
                    }"
                >
                    <i
                        v-for="[ system, count ] in bar.groups"
                        :key="system.name"
                        :style="{ backgroundColor: system.color, flex: count }"
                    ></i>
                </span>
            </div>
            <span
                class="year-tip"
                v-if="hover !== null"
                :style="{ left: offset( hover ) * 100 + '%', '--along': -offset( hover ) * 100 + '%' }"
                aria-hidden="true"
            >
                {{ description( hover ) }}
            </span>
            <!-- Set the bounds before the value. The browser clamps a new
                 year to the old dates if the value changes first. -->
            <input
                type="range"
                :disabled="!span"
                :min="range.start"
                :max="range.end"
                :value="timeline.year"
                :aria-valuetext="description( timeline.year ) + ' published'"
                aria-label="Show papers through year"
                step="1"
                @pointerdown="pause"
                @pointermove="point"
                @pointerleave="hover = null"
                @pointerup="release"
                @keydown="pause"
                @input="emit( 'preview', $event.target.valueAsNumber )"
                @change="select( $event.target.valueAsNumber )"
                @pointercancel="select( $event.target.valueAsNumber )"
            />
        </div>
        <span class="year-limit" v-if="span">{{ range.end }}</span>
    </div>
</template>

<style scoped>
.year-strip,
.year-transport {
    display: flex;
    align-items: center;
}
.year-strip {
    flex: 1;
    min-width: 0;
    max-width: 1220px;
    margin-inline: auto;
    gap: clamp(8px, 1.4vw, 26px);
    color: var(--star-muted);
    font: 12px var(--star-mono);
}
.year-transport {
    gap: 2px;
}
.year-strip button {
    padding: 0;
    width: 37px;
    height: 37px;
    color: var(--star-ink);
}
.year-strip .play {
    color: var(--star-accent);
    background: #142d42;
    border: 1px solid #7cd6fb63;
    border-radius: 50%;
}
.year-strip .play .map-icon {
    fill: currentColor;
    stroke-width: 2.4;
}
.year-strip button:disabled {
    opacity: 0.42;
}
output {
    font: 550 clamp(18px, 2.1vw, 28px) var(--star-mono);
    letter-spacing: -0.04em;
    color: var(--star-ink);
}
.year-range {
    position: relative;
    flex: 1;
    min-width: 0;
    height: 50px;
}
.year-tip {
    position: absolute;
    z-index: 3;
    bottom: calc(100% + 7px);
    pointer-events: none;
    white-space: nowrap;
    transform: translateX(-50%);
    background: #0a1f33f5;
    color: var(--star-ink);
    padding: 6px 10px;
    border-radius: 5px;
    border: 1px solid #87d2ff5e;
}
.year-bars {
    position: absolute;
    inset: 3px 8px 13px;
}
.year-bars span {
    position: absolute;
    bottom: 0;
    display: flex;
    flex-direction: column-reverse;
    border-radius: 2px 2px 0 0;
    overflow: hidden;
    min-width: 2px;
    max-width: 31px;
    transform: translateX(-50%);
    opacity: 0.27;
}
.year-bars .past {
    opacity: 0.68;
}
.year-bars .active {
    opacity: 1;
    box-shadow: 0 0 10px #b8e6ff88;
}
.year-range input {
    position: absolute;
    margin: 0;
    inset: 0;
    width: 100%;
    height: 100%;
    padding: 31px 0 0;
    appearance: none;
    border: 0;
    background: none;
    cursor: pointer;
    touch-action: pan-y;
}
.year-range input::-webkit-slider-runnable-track {
    background: #839fbd;
    height: 2px;
}
.year-range input::-moz-range-track {
    background: #839fbd;
    height: 2px;
}
.year-range input::-webkit-slider-thumb {
    appearance: none;
    width: 16px;
    height: 16px;
    border: 2px solid #162941;
    margin-top: -7px;
    border-radius: 50%;
    background: #e7faff;
    box-shadow: 0 0 12px #76d7f697;
}
.year-range input::-moz-range-thumb {
    width: 12px;
    height: 12px;
    border: 2px solid #162941;
    border-radius: 50%;
    background: #e7faff;
    box-shadow: 0 0 12px #76d7f697;
}
@media (max-width: 920px) {
    .year-limit {
        display: none;
    }
    .year-strip button {
        width: 31px;
        height: 31px;
        min-height: 31px;
    }
}
@media (max-width: 680px) {
    .year-strip {
        width: 100%;
        flex: none;
        order: -1;
        gap: 8px;
    }
    .year-range {
        height: 40px;
    }
    .year-range input {
        padding-top: 21px;
    }
    .year-tip {
        transform: translateX(var(--along));
    }
}
@media (min-width: 460px) and (max-width: 680px) and (max-height: 480px) {
    .year-strip {
        flex: 1;
        width: auto;
        order: 0;
    }
}
</style>
