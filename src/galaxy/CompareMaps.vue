<script setup>
import { computed, inject, nextTick, ref, watch } from 'vue';
import { pairKey } from '../paper-relations.js';
import { destination, mapPath, planetPath, routePath } from './location.js';
import { requestedAddress } from './travel.js';
import { useMapPlayer } from './useMapPlayer.js';
import FormationStage from './FormationStage.vue';
import MapIcon from './MapIcon.vue';
import MapPapers from './MapPapers.vue';

const { atlas, papers, maps, subset, routes, locatable } = defineProps( {
    atlas: Object,
    papers: Array,
    maps: Object,
    subset: Boolean,
    routes: Object,
    locatable: Boolean,
} );
const emit = defineEmits( [ 'visit', 'locate' ] );
const requested = inject( requestedAddress, () => '' );
const root = ref( null );
const scroll = ref( null );
const play = ref( null );
const expanded = ref( false );
const scrubbing = ref( false );
const active = ref( '' );
const selection = computed( () => [ maps.from, maps.to ].filter( Boolean ) );
const links = computed( () => routes.pairs.get( pairKey( maps ) ) || [] );
const stops = [
    {
        at: 0,
        label: '2D',
        meaning: 'Areas',
        note: 'Each box contains the papers in one research area.',
    },
    {
        at: 100,
        label: '3D',
        meaning: 'Years',
        note: 'Height above the base shows the publication year.',
    },
    {
        at: 200,
        label: 'Galaxy',
        meaning: 'Orbits',
        note: 'Earlier papers have inner orbits around the same star.',
    },
];
const { progress, moving, pause, seek, save, toggle, jump, dismiss } = useMapPlayer(
    computed( () => maps.progress ),
    ( n ) => choose( latest(), n ),
);
const current = computed( () => stops[ Math.round( progress.value / 100 ) ] );
const caption = computed( () => {
    const p = Math.round( progress.value );
    if ( p === current.value.at ) return current.value.label + ' · ' + current.value.meaning;
    return p < 100 ? p + '% from 2D to 3D' : p - 100 + '% from 3D to Galaxy';
} );
function latest() {
    const href = requested();
    return ( href.startsWith( mapPath() + '/' ) && destination( atlas, href ).maps ) || maps;
}
function choose( { from, to }, n = Math.round( progress.value ) ) {
    pause();
    const active = latest();
    if ( active.from === from && active.to === to && active.progress === n ) return;
    emit( 'visit', mapPath( from, to, n ) );
}
function change( column, id ) {
    const { from, to } = latest();
    if ( !column ) choose( { from: id, to: id === to ? from : to } );
    else if ( id !== from ) choose( { from, to: id || undefined } );
}
function pick( id, compare ) {
    change( compare ? 1 : 0, compare && id === latest().to ? '' : id );
}
function stopScrub() {
    scrubbing.value = false;
    save();
}
function scrub( event ) {
    scrubbing.value = true;
    seek( Number( event.target.value ) );
}
function visit( address ) {
    pause();
    emit( 'visit', address );
}
watch( selection, () => {
    active.value = '';
} );

function focus( position ) {
    expanded.value = !!position?.mapExpanded;
    if ( Number.isFinite( position?.mapProgress ) ) seek( position.mapProgress );
    nextTick( () => {
        const controls = root.value?.querySelectorAll( '[data-map-control], [data-map-body]' ) || [];
        const target = [ ...controls ].find( ( n ) =>
            position?.paper
                ? n.dataset.mapBody === position.paper
                : position?.control && n.dataset.mapControl === position.control,
        );
        ( target || play.value )?.focus( { preventScroll: true } );
        if ( scroll.value ) scroll.value.scrollTop = position?.scroll || 0;
    } );
}
function remember() {
    return {
        control: document.activeElement?.dataset.mapControl,
        paper: document.activeElement?.dataset.mapBody,
        mapProgress: progress.value,
        mapExpanded: expanded.value,
        scroll: scroll.value.scrollTop,
    };
}
function rememberClick( event ) {
    const control = event.target.closest( 'button[data-map-control]' );
    if ( control ) control.focus( { preventScroll: true } );
}
function close() {
    if ( dismiss() ) return true;
    if ( !expanded.value ) return false;
    expanded.value = false;
    return true;
}
defineExpose( { dismiss: close, focus, remember, pause, revisit: () => seek( maps.progress ) } );
</script>

<template>
    <section
        ref="root"
        class="map-comparison"
        :class="{ wide: expanded }"
        aria-label="Compare maps"
        :data-map-progress="Math.round( progress )"
        :data-playing="moving"
        @click.capture="rememberClick"
    >
        <div class="map-playback">
            <button
                ref="play"
                class="play-maps"
                type="button"
                data-map-control="play"
                :aria-label="moving ? 'Pause map changes' : 'Play map changes'"
                @click="toggle"
            >
                <MapIcon :name="moving ? 'pause' : 'play'" />
                <span>{{ moving ? 'Pause' : 'Play' }}</span>
            </button>
            <div class="map-range">
                <div class="map-chapters" role="group" aria-label="Map positions">
                    <button
                        v-for="stop in stops"
                        :key="stop.at"
                        type="button"
                        :data-map-control="stop.label"
                        :aria-label="stop.label + ' · ' + stop.meaning"
                        :aria-pressed="current === stop"
                        @click="jump( stop.at )"
                    >
                        {{ stop.label }}
                        <span>{{ stop.meaning }}</span>
                    </button>
                </div>
                <input
                    type="range"
                    min="0"
                    max="200"
                    step="1"
                    data-map-control="slider"
                    aria-label="Position between maps"
                    :aria-valuetext="caption"
                    :value="Math.round( progress )"
                    @pointerdown="pause"
                    @input="scrub"
                    @change="stopScrub"
                    @pointerup="scrubbing = false"
                    @pointercancel="scrubbing = false"
                    @blur="scrubbing = false"
                />
            </div>
            <button
                type="button"
                data-map-control="size"
                class="size-maps"
                :aria-label="expanded ? 'Show paper details' : 'Expand the maps'"
                :title="expanded ? 'Show paper details' : 'Expand the maps'"
                :aria-expanded="!expanded"
                @click="expanded = !expanded"
            >
                <MapIcon :name="expanded ? 'list' : 'maximize'" />
            </button>
            <p class="map-note" role="status">{{ current.note }}</p>
        </div>
        <FormationStage
            :atlas="atlas"
            :papers="papers"
            :subset="subset"
            :selection="selection"
            :progress="progress"
            :moving="moving || scrubbing"
            :links="links"
            :active="active"
            @pause="pause"
            @pick="pick"
            @open="visit( planetPath( $event ) )"
            @record="visit( routePath( $event ) )"
            @preview="active = $event"
        />
        <aside
            v-show="!expanded"
            ref="scroll"
            class="map-aside"
            aria-label="Papers on all three maps"
            @pointerdown="pause"
            @focusin="pause"
        >
            <MapPapers
                :atlas="atlas"
                :selection="selection"
                :links="links"
                :locatable="locatable"
                :active="active"
                @preview="active = $event"
                @choose="change"
                @visit="visit"
                @locate="emit( 'locate', $event )"
            />
        </aside>
    </section>
</template>

<style scoped>
.map-comparison {
    --primary: #94e3ff;
    --companion: #ffda8d;
    grid-area: 3 / 1 / -1 / -1;
    display: grid;
    grid-template-rows: minmax(0, 1fr) auto;
    grid-template-columns: minmax(0, 1fr) clamp(308px, 29vw, 428px);
    grid-template-areas: 'map papers' 'playback papers';
    isolation: isolate;
    min-width: 0;
    min-height: 0;
}
.map-playback {
    grid-area: playback;
    display: grid;
    align-items: center;
    grid-template-columns: auto minmax(0, 1fr) auto;
    gap: 0 clamp(14px, 2vw, 36px);
    padding: 12px var(--side-space) max(16px, env(safe-area-inset-bottom));
    background: #071321ee;
    border-top: 1px solid var(--star-edge);
}
.play-maps {
    display: flex;
    align-items: center;
    justify-content: center;
    width: 104px;
    min-height: 42px;
    background-color: #0c2d48;
    border: 1px solid #326082;
    color: var(--primary);
    gap: 7px;
    font-weight: 600;
}
.size-maps {
    width: 40px;
    height: 40px;
    display: grid;
    place-items: center;
    padding: 0;
    background: transparent;
    color: var(--primary);
    border: 1px solid var(--star-edge);
}
.map-range {
    min-width: 0;
}
.map-chapters {
    display: grid;
    grid-template-columns: repeat(3, minmax(0, 1fr));
}
.map-chapters button {
    display: inline-flex;
    align-items: center;
    justify-self: flex-start;
    border: none;
    background-color: transparent;
    padding: 5px;
    font-size: 14px;
    gap: 7px;
    font-weight: 600;
    min-height: 32px;
    color: #c6d5e1;
}
.map-chapters button:nth-child(2) {
    justify-self: center;
}
.map-chapters button:last-child {
    justify-self: flex-end;
}
.map-chapters button[aria-pressed='true'] {
    color: var(--primary);
    text-shadow: 0 0 12px #64c3ff88;
}
.map-chapters span {
    font-weight: 400;
}
.map-range input {
    display: block;
    width: 100%;
    min-height: 26px;
    margin: 0;
    cursor: ew-resize;
    accent-color: var(--primary);
}
.map-note {
    grid-column: 2;
    margin: 2px 0 0 5px;
    color: #b4cbe0;
    font-size: 13px;
}
.map-aside {
    grid-area: papers;
    overflow: auto;
    overscroll-behavior: contain;
    min-height: 0;
    min-width: 0;
    border-left: 1px solid var(--star-edge);
    background: #06121ff0;
    scrollbar-width: thin;
    scrollbar-color: #4a6279 transparent;
}
@media (max-width: 950px) {
    .map-comparison {
        grid-template-columns: minmax(0, 1fr) min(43vw, 320px);
    }
    .map-chapters span,
    .play-maps span {
        display: none;
    }
    .play-maps {
        width: 42px;
        padding: 0;
    }
    .map-note {
        grid-column: 1/-1;
    }
}
@media (max-width: 760px) and (orientation: portrait), (max-width: 479px) {
    .map-comparison {
        grid-template-rows: minmax(0, 1.17fr) auto minmax(0, 1fr);
        grid-template-columns: minmax(0, 1fr);
        grid-template-areas: 'map' 'playback' 'papers';
    }
    .map-aside {
        border-left: 0;
        border-top: 1px solid var(--star-edge);
    }
    .map-playback {
        padding-block: 4px 8px;
    }
    .map-note {
        font-size: 12px;
        min-height: 2.9em;
    }
}
@media (max-height: 530px) {
    .map-playback {
        padding-block: 1px max(2px, env(safe-area-inset-bottom));
    }
    .map-note {
        display: none;
    }
}
.map-comparison.wide {
    grid-template-rows: minmax(0, 1fr) auto;
    grid-template-columns: minmax(0, 1fr);
    grid-template-areas: 'map' 'playback';
}
@media (max-height: 363px) and (max-width: 479px) {
    .map-comparison:not(.wide) {
        grid-template-rows: minmax(0, 1.32fr) auto minmax(0, 1fr);
    }
}
@media (max-width: 575px) {
    .map-playback {
        column-gap: 8px;
    }
    .map-chapters button {
        font-size: 13px;
        padding-inline: 2px;
    }
}
</style>
