<script setup>
import { computed, nextTick, onBeforeUnmount, onMounted, ref, shallowRef, watch } from 'vue';
import { relationTypes } from '../paper-relations.js';
import { lanes } from './atlas.js';
import { flightMapPath, flyPath, planetPath, routePath } from './location.js';
import { flightCourse, flightPoint, flightPose, flightSpace, flightTurn } from './pilot.js';
import { flightTargets } from './flightTargets.js';
import { useRoutePlayer } from './useRoutePlayer.js';
import { useStarRenderer } from './useStarRenderer.js';
import FlightInset from './FlightInset.vue';
import FlightArrival from './FlightArrival.vue';
import MapIcon from './MapIcon.vue';
import ProjectedMap from './ProjectedMap.vue';

const { atlas, voyage } = defineProps( { atlas: Object, voyage: Object } );
const emit = defineEmits( [ 'visit', 'move', 'pick' ] );
const active = computed( () => voyage );
const leg = computed( () => voyage.trace.legs[ voyage.step ] );
const root = ref( null );
const layer = ref( null );
const stage = ref( null );
const play = ref( null );
const layout = shallowRef( null );
const course = computed( () => layout.value && flightCourse( layout.value, leg.value ) );
const turn = computed( () => {
    const prior = voyage.trace.legs[ voyage.step - 1 ];
    if ( layout.value && prior ) return flightTurn( flightCourse( layout.value, prior ), course.value );
} );
const { playing, progress, bearing, finished, last, pause, toggle, seek, jump } = useRoutePlayer(
    active,
    turn,
    ( step ) => emit( 'visit', flyPath( voyage, step ) ),
);
const pose = computed( () => {
    if ( bearing.value < 1 && turn.value ) return turn.value.sample( bearing.value );
    return course.value && flightPose( course.value, progress.value );
} );
const targets = computed( () =>
    flightTargets( layout.value, course.value, leg.value, pose.value, progress.value ),
);
const chart = computed( () =>
    layout.value.bodies.map( ( body ) => flightPoint( layout.value, pose.value, body ) ).filter( Boolean ),
);
const chartLights = shallowRef( new Map() );
const { quality } = useStarRenderer( layer, layout, pose, () => !!layout.value, chartLights );
const profile = computed( () =>
    bearing.value < 1
        ? 'turn'
        : progress.value === 0
          ? 'departure'
          : progress.value === 1
            ? 'arrival'
            : 'travel',
);
const progressLabel = computed( () =>
    profile.value === 'departure' || profile.value === 'turn'
        ? 'At ' + leg.value.from
        : profile.value === 'arrival'
          ? 'At ' + leg.value.to
          : Math.round( 100 * progress.value ) + '% to ' + leg.value.to,
);
const path = computed( () => flightMapPath( voyage ) );
const point = ( p ) => ( { left: p.x + 'px', top: p.y + 'px' } );
function description( link ) {
    return (
        relationTypes[ link.type ].label +
        ' · ' +
        link.from +
        ( relationTypes[ link.type ].directed ? ' → ' : ' — ' ) +
        link.to
    );
}
function visit( href ) {
    pause();
    emit( 'visit', href );
}
function focus( position ) {
    if ( Number.isFinite( position?.progress ) ) seek( position.progress, position.bearing );
    nextTick( () => {
        const match = [ ...( root.value?.querySelectorAll( '[data-flight-control]' ) || [] ) ].find(
            ( n ) => n.dataset.flightControl === position?.control && !n.disabled,
        );
        ( match || play.value )?.focus( { preventScroll: true } );
    } );
}
function remember() {
    return {
        progress: progress.value,
        bearing: bearing.value,
        control: document.activeElement?.dataset.flightControl,
    };
}
defineExpose( { pause, focus, remember, dismiss: pause, revisit: () => seek( 0 ) } );

let observer;
function size( force = false ) {
    const width = stage.value?.clientWidth;
    const height = stage.value?.clientHeight;
    if ( !width || !height ) {
        pause();
        layout.value = null;
    } else if ( force || layout.value?.width !== width || layout.value.height !== height ) {
        layout.value = flightSpace( atlas, width, height );
    }
}
watch(
    () => atlas,
    () => size( true ),
);
watch( pose, ( next ) => {
    if ( next ) emit( 'move', next );
} );
onMounted( () => {
    size();
    observer = new ResizeObserver( () => size() );
    observer.observe( stage.value );
} );
onBeforeUnmount( () => observer?.disconnect() );
</script>

<template>
    <section
        ref="root"
        class="route-flight"
        aria-label="Flight along the selected path"
        :data-phase="profile"
        :data-playing="playing"
        :data-flight-step="voyage.step + 1"
    >
        <div ref="stage" class="galaxy-stage flight-window" :data-renderer="quality">
            <div ref="layer" class="flight-layer" aria-hidden="true"></div>
            <template v-if="layout">
                <ProjectedMap
                    v-if="quality !== 'webgl'"
                    :layout="layout"
                    :pose="pose"
                    :points="chart"
                    :sites="[]"
                    :lights="chartLights"
                />
                <button
                    type="button"
                    data-flight-control="path"
                    class="inset-button"
                    title="View the complete path"
                    :aria-label="'View path from ' + voyage.from + ' to ' + voyage.to"
                    @click="visit( path )"
                >
                    <FlightInset :voyage="voyage" :layout="layout" :progress="pose.fraction" />
                    <span>
                        {{ voyage.from }} · {{ voyage.to }}
                        <MapIcon name="open" />
                    </span>
                </button>

                <svg aria-hidden="true" class="flight-links">
                    <g
                        v-for="lane in targets.lanes"
                        :key="lane.link.id"
                        fill="none"
                        stroke-linecap="round"
                    >
                        <path :d="lane.path" stroke-width="6" stroke="#041325d9" />
                        <path
                            :d="lane.path"
                            stroke-width="2.5"
                            :stroke="lanes[ lane.link.type ].color"
                            :stroke-dasharray="lanes[ lane.link.type ].dash"
                        />
                    </g>
                    <g
                        v-for="planet in targets.labels"
                        :key="planet.key"
                        :transform="'translate(' + planet.x + ' ' + planet.y + ')'"
                        :stroke="planet.color"
                        fill="none"
                    >
                        <circle :r="planet.size * 0.5 + 2" stroke-width="1" opacity=".52" />
                        <circle
                            :r="planet.size * 0.5 + 6"
                            stroke-width="2.6"
                            pathLength="100"
                            stroke-dasharray="6 19"
                            stroke-dashoffset="3"
                        />
                    </g>
                </svg>

                <button
                    v-for="body in targets.labels"
                    :key="body.key"
                    class="flight-world"
                    :data-flight-control="body.key"
                    :data-flight-planet="body.planet.id"
                    :style="{
                        ...point( body ),
                        '--diameter': body.size + 'px',
                        '--tint': body.color,
                    }"
                    type="button"
                    :aria-label="'Open planet ' + body.planet.id + ' · ' + body.planet.paper.title"
                    @click="visit( planetPath( body.planet ) )"
                >
                    <span
                        class="flight-label"
                        :style="{
                            left: 'calc(50% + ' + body.dx + 'px)',
                            top: 'calc(50% + ' + body.dy + 'px)',
                            width: body.w + 'px',
                            height: body.h + 'px',
                        }"
                    >
                        <b v-if="body.name">{{ body.planet.name }}</b>
                        <span>
                            {{ body.planet.id }}
                            <template v-if="body.name">· {{ body.planet.paper.year }}</template>
                        </span>
                        <small v-if="body.full">{{ body.planet.system }}</small>
                    </span>
                </button>

                <template v-for="lane in targets.lanes" :key="lane.link.id">
                    <button
                        v-if="lane.marker"
                        class="flight-marker"
                        type="button"
                        :data-flight-control="'marker-' + lane.link.id"
                        :data-flight-marker="lane.link.id"
                        :aria-label="'Read source · ' + description( lane.link )"
                        :title="description( lane.link )"
                        :style="{ ...point( lane ), '--tint': lanes[ lane.link.type ].color }"
                        @click="visit( routePath( lane.link ) )"
                    >
                        <svg aria-hidden="true" viewBox="-10 -10 20 20">
                            <path
                                v-if="relationTypes[ lane.link.type ].directed"
                                :transform="'rotate(' + lane.angle + ')'"
                                fill="currentColor"
                                d="M-7 -7 9 0-7 7-3 0Z"
                            />
                            <path
                                v-else
                                stroke="currentColor"
                                stroke-width="2"
                                fill="none"
                                d="M0-7 7 0 0 7-7 0Z"
                            />
                        </svg>
                    </button>
                </template>
                <FlightArrival
                    v-if="profile === 'arrival'"
                    :layout="layout"
                    :planet="course.to.planet"
                    :playing="playing"
                    @pause="pause"
                    @land="visit( planetPath( course.to.planet, null, true ) )"
                />
                <p v-if="quality === 'fallback'" class="fallback-label">Simplified view</p>
            </template>
        </div>

        <div class="flight-console">
            <div class="flight-navigation">
                <button
                    type="button"
                    class="icon-button"
                    data-flight-control="previous"
                    :disabled="!voyage.step"
                    aria-label="Previous step"
                    title="Previous step"
                    @click="jump( voyage.step - 1 )"
                >
                    <MapIcon name="previous" />
                </button>
                <button
                    ref="play"
                    type="button"
                    class="play-flight"
                    data-flight-control="play"
                    :aria-label="
                        playing ? 'Pause flight' : finished ? 'Replay flight' : 'Play flight'
                    "
                    @click="toggle"
                >
                    <MapIcon :name="playing ? 'pause' : 'play'" />
                    <span>{{ playing ? 'Pause' : finished ? 'Replay' : 'Play' }}</span>
                </button>
                <button
                    type="button"
                    class="icon-button"
                    data-flight-control="next"
                    :disabled="last"
                    aria-label="Next step"
                    title="Next step"
                    @click="jump( voyage.step + 1 )"
                >
                    <MapIcon name="next" />
                </button>
            </div>
            <div class="flight-seek">
                <div class="flight-position">
                    <select
                        aria-label="Flight step"
                        data-flight-control="steps"
                        :value="voyage.step"
                        @change="jump( $event.target.selectedIndex )"
                    >
                        <option v-for="( step, i ) in voyage.trace.legs" :key="i" :value="i">
                            {{ i + 1 }}/{{ voyage.trace.legs.length }} · {{ step.from }} to
                            {{ step.to }}
                        </option>
                    </select>
                    <span>{{ progressLabel }}</span>
                </div>
                <input
                    type="range"
                    min="0"
                    max="1000"
                    step="1"
                    :style="{ '--fill': progress * 100 + '%' }"
                    :value="Math.round( 1000 * progress )"
                    :aria-valuetext="progressLabel"
                    data-flight-control="slider"
                    aria-label="Position in the current step"
                    @pointerdown="pause"
                    @input="seek( $event.target.valueAsNumber / 1000 )"
                />
            </div>
            <div class="flight-records" aria-label="Sources for this step">
                <button
                    v-for="link in leg.links"
                    :key="link.id"
                    type="button"
                    :data-flight-control="link.id"
                    :data-flight-link="link.id"
                    :style="{ '--tint': lanes[ link.type ].color }"
                    :title="'Read source · ' + description( link )"
                    :aria-label="'Read source · ' + description( link )"
                    @click="visit( routePath( link ) )"
                >
                    <span>{{ relationTypes[ link.type ].label }}</span>
                    <small>
                        {{ link.from }} {{ relationTypes[ link.type ].directed ? '→' : '—' }}
                        {{ link.to }}
                        <MapIcon name="open" />
                    </small>
                </button>
            </div>
            <button
                type="button"
                class="new-flight"
                data-flight-control="change"
                @click="emit( 'pick' )"
                aria-label="Find another path"
                title="Find another path"
            >
                <MapIcon name="path" />
                <span>Change path</span>
            </button>
            <p class="sr-only" role="status">
                Step {{ voyage.step + 1 }} of {{ voyage.trace.legs.length }}. {{ leg.from }} to
                {{ leg.to }}. {{ leg.links.map( description ).join( '. ' ) }}
            </p>
        </div>
    </section>
</template>

<style scoped>
.route-flight {
    grid-area: 3 / 1 / -1 / -1;
    display: grid;
    grid-template-rows: minmax(0, 1fr) auto;
    grid-template-columns: minmax(0, 1fr);
    grid-template-areas: 'map' 'console';
    min-width: 0;
    min-height: 0;
    isolation: isolate;
}
.flight-window {
    position: relative;
    min-width: 0;
    min-height: 0;
    overflow: hidden;
    user-select: none;
    background:
        radial-gradient(ellipse 72% 77% at 23% 70%, #f9943630, transparent 86%),
        radial-gradient(ellipse 72% 90% at 86% 11%, #416bcd3b, transparent 76%);
}
.flight-layer,
.flight-links,
.flight-window :deep(canvas),
.flight-window :deep(.projected-map) {
    position: absolute;
    inset: 0;
    width: 100%;
    height: 100%;
    pointer-events: none;
}
.flight-world,
.flight-marker,
.flight-label {
    position: absolute;
    transform: translate(-50%, -50%);
    display: grid;
    place-items: center;
    padding: 0;
}
.flight-window .flight-world {
    background: transparent;
    width: var(--diameter);
    height: var(--diameter);
    border: 0;
    border-radius: 50%;
}
.flight-world:hover,
.flight-world:focus-visible {
    box-shadow: 0 0 24px var(--tint);
}
.flight-label {
    align-content: center;
    color: var(--tint);
    text-align: center;
    text-shadow: 0 1px 4px #02050b;
    font: 600 12px/1.35 var(--star-mono);
    border-radius: 5px;
    background: linear-gradient(90deg, transparent, #020b1aeb 16%, #020b1aeb 84%, transparent);
}
.flight-label b,
.flight-label small {
    display: block;
    overflow: hidden;
    text-overflow: ellipsis;
    max-width: 100%;
    font:
        660 15px/1.25 system-ui,
        sans-serif;
    color: white;
    white-space: nowrap;
}
.flight-label small {
    font-size: 12px;
    line-height: 1.4;
    font-weight: 500;
    color: #c1d4e5;
}
.flight-window .flight-marker {
    width: 30px;
    height: 30px;
    color: var(--tint);
    background: #061428;
    border: 1.5px solid;
    border-radius: 50%;
    box-shadow:
        0 0 16px #070c1d,
        0 0 6px currentColor;
}
.flight-marker svg {
    width: 18px;
    height: 18px;
}
.flight-window .flight-marker:hover {
    background: #193547;
    box-shadow: 0 0 20px currentColor;
}
.inset-button,
.fallback-label {
    position: absolute;
    left: var(--side-space);
    border: 1px solid var(--star-edge);
    color: #d4eaff;
    background: #010c1eb8;
    border-radius: 6px;
    font: 600 12px/1.35 var(--star-mono);
}
.inset-button {
    top: 14px;
    padding: 6px 4px 9px;
    width: clamp(148px, 13.7vw, 230px);
}
.inset-button span,
.flight-records small {
    display: flex;
    align-items: center;
    justify-content: center;
    gap: 8px;
}
.inset-button .map-icon,
.flight-records .map-icon {
    width: 14px;
    height: 14px;
}
.fallback-label {
    bottom: 8px;
    padding: 4px 7px;
    color: var(--star-ink);
}
.flight-console {
    grid-area: console;
    display: flex;
    align-items: center;
    gap: clamp(12px, 2vw, 42px);
    padding: 16px var(--side-space) max(16px, env(safe-area-inset-bottom));
    background: #050f1df2;
    border-top: 1px solid var(--star-edge);
}
.flight-navigation,
.flight-position,
.play-flight,
.new-flight,
.flight-records {
    display: flex;
    align-items: center;
}
.flight-navigation {
    gap: 4px;
    color: var(--star-accent);
}
.flight-navigation button:disabled {
    opacity: 0.35;
    pointer-events: none;
}
.play-flight,
.new-flight {
    gap: 6px;
    justify-content: center;
    min-height: 40px;
    padding: 5px 12px;
    color: var(--star-accent);
    border: 1px solid var(--star-edge);
    background: #0f2437;
    white-space: nowrap;
}
.play-flight {
    width: 108px;
    color: #ffe3ac;
    background: #53381c94;
    border-color: #ffde9e59;
    font-weight: 650;
}
.flight-seek {
    min-width: 0;
    flex: 1 1 300px;
}
.flight-position {
    color: var(--star-muted);
    justify-content: space-between;
    gap: 6px;
    white-space: nowrap;
    font: 550 12px/1.4 var(--star-mono);
}
.flight-position select {
    color: var(--star-ink);
    background: #0d2033;
    padding: 4px 22px 4px 8px;
    min-width: 0;
    min-height: 30px;
    border: 1px solid var(--star-edge);
    font-size: 13px;
    font-family: system-ui, sans-serif;
}
.flight-seek input {
    display: block;
    margin: 0;
    padding: 0;
    height: 26px;
    min-height: 0;
    width: 100%;
    appearance: none;
    -webkit-appearance: none;
    --progress: linear-gradient(to right, #ffd697 var(--fill), #364c62 var(--fill));
    cursor: pointer;
    border: none;
    background: transparent;
}
.flight-seek input::-webkit-slider-runnable-track {
    background: var(--progress);
    height: 4px;
    border-radius: 3px;
}
.flight-seek input::-moz-range-track {
    background: var(--progress);
    height: 4px;
    border-radius: 3px;
}
.flight-seek input::-webkit-slider-thumb {
    appearance: none;
    -webkit-appearance: none;
    margin-top: -5px;
    width: 14px;
    height: 14px;
    border-radius: 50%;
    background: #ffde9e;
    border: 2px solid #53381c;
    box-shadow: 0 0 6px #ffd38440;
}
.flight-seek input::-moz-range-thumb {
    width: 11px;
    height: 11px;
    background: #ffde9e;
    border-radius: 50%;
    border: 2px solid #53381c;
}
.flight-records {
    flex: 1.5 1 auto;
    width: 340px;
    min-width: 0;
    gap: 8px;
    justify-content: flex-end;
}
.flight-records button {
    display: grid;
    justify-items: center;
    align-content: center;
    gap: 4px;
    padding: 5px 8px;
    min-width: 0;
    max-width: 210px;
    flex: 1 1 0;
    min-height: 54px;
    border: 1px solid color-mix(in srgb, var(--tint) 48%, transparent);
    background: color-mix(in srgb, var(--tint) 9%, #050f1d);
    color: var(--tint);
    font-size: 13px;
    font-weight: 650;
    line-height: 1.15;
    text-align: center;
}
.flight-records small {
    color: #f3f9ff;
    white-space: nowrap;
    font: 540 12px/1.25 var(--star-mono);
}
@media (max-width: 1080px) {
    .new-flight span {
        display: none;
    }
    .new-flight {
        padding: 4px 9px;
    }
    .flight-position > span {
        display: none;
    }
    .flight-records {
        gap: 6px;
    }
    .flight-records button {
        font-size: 12px;
        padding: 4px;
    }
}
@media (max-width: 800px) {
    .inset-button {
        display: none;
    }
    .flight-console {
        gap: 10px;
    }
    .play-flight {
        width: 42px;
        padding: 0;
    }
    .play-flight span {
        display: none;
    }
    .flight-records small {
        gap: 3px;
    }
    .flight-navigation {
        gap: 1px;
    }
}
@media (max-width: 716px) and (min-height: 425px) {
    .flight-console {
        display: grid;
        grid-template-columns: auto 1fr auto;
        padding: 9px 12px max(12px, env(safe-area-inset-bottom));
        gap: 5px 8px;
    }
    .flight-records {
        grid-column: 1/-1;
        grid-row: 2;
        justify-content: center;
        width: 100%;
    }
    .flight-position select {
        width: 100%;
        font-size: 12px;
    }
    .flight-records button {
        max-width: none;
    }
    .flight-label b {
        font-size: 13px;
    }
    .flight-label small {
        font-size: 11px;
    }
}
@media (max-height: 424px) {
    .inset-button,
    .fallback-label {
        display: none;
    }
    .flight-console {
        padding: 5px 10px;
        gap: 5px;
    }
    .flight-seek {
        flex: 0 1 155px;
    }
    .flight-position select {
        width: 100%;
        font-size: 12px;
        padding-inline: 5px 14px;
    }
    .flight-records {
        flex: 1 2 250px;
    }
    .flight-records small {
        gap: 3px;
    }
}
@media (max-width: 640px) and (max-height: 424px) {
    .new-flight {
        display: none;
    }
    .flight-records small .map-icon {
        display: none;
    }
    .flight-records {
        gap: 4px;
    }
}
@media (max-width: 534px) and (max-height: 424px) {
    .flight-records button span {
        display: none;
    }
    .flight-records {
        flex-direction: column;
        flex: 1 1 90px;
        gap: 2px;
    }
    .flight-records button {
        padding: 2px 4px;
        min-height: 23px;
        width: 100%;
    }
}
@media (max-width: 360px) {
    .flight-navigation .icon-button {
        width: 26px;
    }
    .flight-console {
        padding-inline: 6px;
        column-gap: 3px;
    }
    .flight-records small .map-icon {
        display: none;
    }
    .flight-position select {
        padding-left: 5px;
    }
}
</style>
