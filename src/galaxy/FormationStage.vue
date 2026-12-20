<script setup>
import { computed, onBeforeUnmount, onMounted, ref, shallowRef, useId, watch } from 'vue';
import { lanes } from './atlas.js';
import { formationLanes, formationLabels } from './formationLabels.js';
import { mapContact } from './mapContact.js';
import { formationFrame, formationLayout, orbitKey } from './mapFormation.js';
import { labelTrack } from './formationMotion.js';
import { useStarRenderer } from './useStarRenderer.js';
import ProjectedMap from './ProjectedMap.vue';

const { atlas, papers, subset, selection, progress, moving, links, active } = defineProps( {
    atlas: Object,
    papers: Array,
    subset: Boolean,
    selection: Array,
    progress: Number,
    moving: Boolean,
    links: Array,
    active: String,
} );
const emit = defineEmits( [ 'pick', 'open', 'record', 'pause', 'preview' ] );
const screen = ref( null );
const layer = ref( null );
const marker = useId();
const layout = shallowRef( null );
const lights = shallowRef( new Map() );
const frame = computed( () => layout.value && formationFrame( layout.value, progress ) );
const pose = computed( () => frame.value?.pose );
const worlds = computed( () => frame.value?.points.filter( ( body ) => body.planet ) );
const track = computed( () => layout.value && labelTrack( layout.value, selection ) );
const labels = computed( () => {
    if ( !frame.value ) return [];
    return moving
        ? track.value( frame.value, progress )
        : formationLabels( layout.value, frame.value, selection );
} );
// Keep sources available in the panel. Draw the connecting lines when
// the endpoints come to rest, so a passing planet cannot cut a line in two.
const ink = computed( () =>
    moving ? Math.max( 0, 1 - Math.abs( Math.round( progress / 100 ) * 100 - progress ) / 5 ) : 1,
);
const routes = computed( () =>
    ink.value ? formationLanes( layout.value, frame.value, labels.value, links ) : [],
);
const { quality } = useStarRenderer( layer, layout, pose, () => !!layout.value, lights );
const tint = ( i ) => ( i ? 'var(--companion)' : 'var(--primary)' );
const at = ( point, width, height ) => ( {
    left: point.x + 'px',
    top: point.y + 'px',
    width: width + 'px',
    height: height + 'px',
} );
const pad = ( body ) => body.r + 6;
const key = ( p ) => selection.indexOf( p.planet.id );
const ring = ( p ) => ( key( p ) >= 0 ? tint( key( p ) ) : p.color );

const help = useId();
const focused = ref( '' );
const hovered = ref( '' );
const inspected = computed( () => {
    if ( moving || !worlds.value ) return;
    const id = hovered.value || focused.value;
    const body = id && worlds.value.find( ( point ) => point.planet.id === id );
    if ( !body ) return;
    const { planet } = body;
    const ring = atlas.areas.get( planet.system ).paperIds.indexOf( planet.id ) + 1;
    return { planet, ring, above: body.y > layout.value.height / 2 };
} );
function point( event, planet ) {
    if ( !moving && !event.buttons && event.pointerType !== 'touch' ) hovered.value = planet.id;
}
function focus( event, planet ) {
    emit( 'pause' );
    if ( event.currentTarget.matches( ':focus-visible' ) ) {
        hovered.value = '';
        focused.value = planet.id;
    }
}
function navigate( event, planet ) {
    if (
        event.defaultPrevented ||
        event.isComposing ||
        event.ctrlKey ||
        event.metaKey ||
        event.altKey
    )
        return;
    if ( event.shiftKey && event.key === 'Enter' ) {
        event.preventDefault();
        if ( !event.repeat ) emit( 'pick', planet.id, true );
        return;
    }
    const next = orbitKey( atlas, planet, event.key );
    if ( !next ) return;
    event.preventDefault();
    hovered.value = '';
    focused.value = next.id;
    const buttons = screen.value.querySelectorAll( '[data-map-body]' );
    const target = [ ...buttons ].find( ( el ) => el.dataset.mapBody === next.id );
    target?.focus( { preventScroll: true } );
}
watch(
    () => moving,
    () => {
        hovered.value = '';
    },
);

const listeners = new AbortController();
let observer;
function size( force = false ) {
    const width = screen.value?.clientWidth,
        height = screen.value?.clientHeight;
    if ( !width || !height ) {
        emit( 'pause' );
        layout.value = null;
    } else if ( force || layout.value?.width !== width || layout.value?.height !== height ) {
        layout.value = formationLayout( atlas, papers, subset, width, height );
    }
}
watch(
    () => [ atlas, papers, subset ],
    () => size( true ),
);
onMounted( () => {
    size();
    mapContact( screen.value, listeners.signal );
    observer = new ResizeObserver( () => size() );
    observer.observe( screen.value );
} );
onBeforeUnmount( () => {
    listeners.abort();
    observer?.disconnect();
} );
</script>

<template>
    <div
        ref="screen"
        class="galaxy-stage formation-stage"
        :data-renderer="quality"
        @pointerdown="emit( 'pause' )"
    >
        <span :id="help" class="sr-only">
            Use Left and Right for orbits and Up and Down for research areas. Press Enter to focus
            on this paper. Use Shift + Enter to add or remove the second paper.
        </span>
        <svg
            v-if="frame && frame.fade.plates"
            aria-hidden="true"
            class="projection"
            :opacity="frame.fade.plates"
        >
            <g
                v-for="area in frame.areas"
                :key="area.name"
                :color="atlas.areas.get( area.name ).color"
            >
                <polygon
                    :points="area.corners"
                    stroke="currentColor"
                    stroke-opacity=".61"
                    fill="currentColor"
                    fill-opacity=".075"
                />
                <text
                    v-if="frame.fade.titles && area.font >= 10"
                    :x="area.title.x"
                    :y="area.title.y"
                    :font-size="area.font"
                    :opacity="frame.fade.titles"
                    fill="currentColor"
                >
                    {{ area.name }}
                </text>
            </g>
            <g v-for="p in worlds" :key="p.key" :color="ring( p )">
                <polygon
                    v-if="frame.fade.cards"
                    :opacity="frame.fade.cards"
                    :points="p.pad"
                    stroke="currentColor"
                    :stroke-opacity="key( p ) >= 0 ? 0.8 : 0.23"
                    fill="#030f20"
                    fill-opacity=".6"
                />
                <g v-if="frame.fade.axis" :opacity="frame.fade.axis">
                    <ellipse
                        :cx="p.foot.x"
                        :cy="p.foot.y"
                        :rx="Math.max( 2, p.r * 0.58 )"
                        :ry="Math.max( 1.5, p.r * 0.3 )"
                        fill="currentColor"
                        fill-opacity=".65"
                    />
                    <line
                        :x1="p.foot.x"
                        :y1="p.foot.y"
                        :x2="p.x"
                        :y2="p.y"
                        stroke="currentColor"
                        :stroke-width="key( p ) >= 0 ? 2 : 1"
                        :stroke-opacity="key( p ) >= 0 ? 1 : 0.5"
                    />
                </g>
            </g>
            <g v-if="frame.fade.axis" class="date-scale" :opacity="frame.fade.axis">
                <line
                    :x1="frame.axis.start.x"
                    :x2="frame.axis.end.x"
                    :y1="frame.axis.start.y"
                    :y2="frame.axis.end.y"
                    stroke="#9fc1db"
                />
                <g
                    v-for="tick in frame.axis.ticks"
                    :key="tick.year"
                    :transform="'translate(' + frame.axis.start.x + ' ' + tick.y + ')'"
                >
                    <line x1="-4" x2="4" stroke="#9fc1db" />
                    <text x="-22" font-size="11">{{ tick.year }}</text>
                </g>
            </g>
        </svg>
        <div ref="layer" class="formation-layer" aria-hidden="true"></div>
        <template v-if="frame">
            <ProjectedMap
                v-if="quality !== 'webgl'"
                :layout="layout"
                :pose="pose"
                :points="frame.points"
                :sites="[]"
                :lights="lights"
            />
            <svg aria-hidden="true" class="projection">
                <defs>
                    <marker
                        v-for="( lane, type ) in lanes"
                        :id="marker + type"
                        :key="type"
                        refX="5"
                        refY="4"
                        markerWidth="10"
                        markerHeight="8"
                        markerUnits="userSpaceOnUse"
                        orient="auto"
                    >
                        <path d="M0 0L10 4L0 8L2 4Z" :fill="lane.color" />
                    </marker>
                </defs>
                <g
                    v-for="{ link, path, directed } in routes"
                    :key="link.id"
                    fill="none"
                    :opacity="ink * ( active && active !== link.id ? 0.42 : 1 )"
                >
                    <path :d="path" stroke="#040c1d" stroke-width="4" opacity=".86" />
                    <path
                        :d="path"
                        :stroke="lanes[ link.type ].color"
                        :stroke-width="active === link.id ? 3 : 1.9"
                        :stroke-dasharray="lanes[ link.type ].dash"
                        :marker-mid="directed ? 'url(#' + marker + link.type + ')' : undefined"
                    />
                    <path
                        :d="path"
                        :data-map-route="link.id"
                        stroke="transparent"
                        stroke-width="10"
                        class="relation"
                        @pointerenter="emit( 'preview', link.id )"
                        @pointerleave="emit( 'preview', '' )"
                        @click="emit( 'record', link )"
                    />
                </g>
                <g v-if="frame.fade.titles" :opacity="frame.fade.titles">
                    <template v-for="p in worlds" :key="p.key">
                        <text
                            v-if="p.r >= 10 && key( p ) < 0"
                            :x="p.x + p.r + 11"
                            :y="p.y"
                            font-size="10"
                            fill="#def2ff"
                            class="map-id"
                        >
                            {{ p.planet.id }}
                        </text>
                    </template>
                </g>
                <g
                    v-for="( label, i ) in labels"
                    :key="label.world.key"
                    :stroke="tint( i )"
                    fill="none"
                >
                    <line
                        :x1="label.world.x"
                        :y1="label.world.y"
                        :x2="label.x"
                        :y2="label.y"
                        :stroke-dasharray="'0 ' + pad( label.world ) + ' 1000 0'"
                    />
                    <circle
                        :cx="label.world.x"
                        :cy="label.world.y"
                        :r="pad( label.world )"
                        stroke="#030b17"
                        stroke-width="4"
                    />
                    <circle
                        :cx="label.world.x"
                        :cy="label.world.y"
                        :r="pad( label.world )"
                        stroke-width="2"
                        :stroke-dasharray="i ? '5 3' : undefined"
                    />
                </g>
            </svg>
            <button
                v-for="p in worlds"
                :key="p.key"
                class="formation-target"
                type="button"
                :tabindex="( focused || selection[ 0 ] ) === p.planet.id ? 0 : -1"
                :aria-describedby="help"
                aria-keyshortcuts="ArrowLeft ArrowRight ArrowUp ArrowDown Home End Shift+Enter"
                :aria-label="
                    p.planet.id +
                    ' · ' +
                    p.planet.name +
                    ' · ' +
                    p.planet.paper.year +
                    ' · ' +
                    p.planet.system +
                    ( key( p ) === 1 ? ' · Second paper' : '' )
                "
                :aria-pressed="key( p ) === 0"
                :data-map-body="p.planet.id"
                :style="{ ...at( p, 2 * p.hit, 2 * p.hit ), zIndex: p.layer, '--area': p.color }"
                @pointermove="point( $event, p.planet )"
                @pointerleave="hovered = ''"
                @focus="focus( $event, p.planet )"
                @blur="focused = ''"
                @keydown="navigate( $event, p.planet )"
                @click="emit( 'pick', p.planet.id, $event.shiftKey )"
            ></button>
            <button
                v-for="( label, i ) in labels"
                :key="label.world.key + '-tag'"
                type="button"
                class="formation-tag"
                tabindex="0"
                :data-map-control="'tag-' + label.world.planet.id"
                :data-map-label="label.world.planet.id"
                :style="{ ...at( label, label.w, label.h ), '--mark': tint( i ) }"
                :aria-label="
                    'Open planet ' + label.world.planet.id + ' · ' + label.world.planet.paper.year
                "
                :title="label.world.planet.name"
                @click="emit( 'open', label.world.planet )"
            >
                <b>{{ label.world.planet.id }}</b>
                <span v-if="label.w >= 80">{{ label.world.planet.paper.year }}</span>
            </button>
            <div
                v-if="inspected"
                aria-hidden="true"
                class="map-inspection"
                :class="{ above: inspected.above }"
                :data-inspect-paper="inspected.planet.id"
                :style="{ '--area': inspected.planet.color }"
            >
                <strong>
                    <b>{{ inspected.planet.id }}</b>
                    {{ inspected.planet.name }}
                    <span>{{ inspected.planet.paper.year }}</span>
                </strong>
                <span>{{ inspected.planet.system }} · Orbit {{ inspected.ring }}</span>
                <small v-if="focused && !hovered">
                    ← → Orbits · ↑ ↓ Areas · Shift + Enter to compare
                </small>
            </div>
        </template>
    </div>
</template>

<style scoped>
.formation-stage {
    position: relative;
    min-width: 0;
    min-height: 0;
    overflow: hidden;
    isolation: isolate;
    user-select: none;
    background: #020d1c29;
}
.formation-layer,
.formation-stage :deep(canvas),
.formation-stage :deep(.projected-map),
.projection {
    position: absolute;
    inset: 0;
    width: 100%;
    height: 100%;
    pointer-events: none;
}
.projection text {
    text-anchor: middle;
    dominant-baseline: central;
    font-weight: 600;
    paint-order: stroke fill;
    stroke: #040d1c;
    stroke-width: 3;
}
.projection .map-id,
.date-scale {
    font-family: var(--star-mono);
    fill: #d0e4f4;
}
.relation {
    pointer-events: stroke;
    cursor: pointer;
}
.formation-stage button {
    position: absolute;
    transform: translate(-50%, -50%);
    padding: 0;
    touch-action: manipulation;
}
.formation-stage .formation-target {
    border: none;
    background: transparent;
    border-radius: 50%;
}
.formation-stage .formation-target:focus-visible {
    z-index: 56 !important;
    outline: 2px solid white;
    outline-offset: 2px;
    box-shadow: 0 0 0 7px #011026bd;
}
.map-inspection {
    position: absolute;
    z-index: 57;
    bottom: 9px;
    left: 50%;
    transform: translateX(-50%);
    width: max-content;
    max-width: calc(100% - 12px);
    padding: 8px 15px;
    pointer-events: none;
    color: #c3d8ef;
    background: #061629f5;
    border: 1px solid #486178;
    border-left: 3px solid var(--area);
    border-radius: 7px;
    box-shadow: 0 3px 15px #0109138c;
    font-size: 12px;
}
.map-inspection.above {
    top: 9px;
    bottom: auto;
}
.map-inspection strong {
    display: flex;
    align-items: baseline;
    justify-content: space-between;
    gap: 12px;
    color: #edf8ff;
    font-size: 14px;
}
.map-inspection b,
.map-inspection strong span {
    font: 600 13px var(--star-mono);
    color: var(--area);
}
.map-inspection small {
    display: block;
    margin-top: 2px;
    color: #a8c4de;
    font-size: 12px;
}
@media (max-width: 620px), (max-height: 530px) {
    .map-inspection {
        padding: 4px 8px;
    }
    .map-inspection strong {
        gap: 6px;
        font-size: 13px;
    }
    .map-inspection small {
        display: none;
    }
}
@media (hover: hover) {
    .formation-stage .formation-target:hover {
        box-shadow:
            0 0 0 1.5px var(--area),
            0 0 12px var(--area);
    }
}
.formation-stage .formation-tag {
    display: flex;
    align-items: center;
    justify-content: center;
    z-index: 55;
    color: #e2edf9;
    border: 1px solid var(--mark);
    background: #061429f2;
    border-radius: 5px;
    box-shadow: 0 3px 14px #000b;
    font: 500 13px/1 var(--star-mono);
    gap: 8px;
}
.formation-stage .formation-tag:hover {
    background: #112940;
}
.formation-tag b {
    color: var(--mark);
}
</style>
