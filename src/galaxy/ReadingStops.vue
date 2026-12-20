<script setup>
import { computed } from 'vue';
import { relationTypes } from '../paper-relations.js';
import { lanes } from './atlas.js';
import { routePath, stopPath } from './location.js';
import MapIcon from './MapIcon.vue';

const { route, atlas } = defineProps( { route: Object, atlas: Object } );
const emit = defineEmits( [ 'visit' ] );
const stops = computed( () => route.trace.ids.map( ( id ) => atlas.planets.get( id ) ) );
const legs = computed( () =>
    route.trace.legs.map( ( step ) => ( {
        ...step,
        label:
            step.from +
            ' to ' +
            step.to +
            ' · ' +
            step.links.map( ( link ) => relationTypes[ link.type ].label ).join( ', ' ),
    } ) ),
);
function jump( i ) {
    const planet = stops.value[ i ];
    if ( planet ) emit( 'visit', stopPath( route, planet ) );
}
</script>

<template>
    <nav class="reading-stops" aria-label="Reading path">
        <button
            class="move-stop"
            type="button"
            title="Previous paper on this path"
            aria-label="Previous stop"
            :disabled="!route.step"
            @click="jump( route.step - 1 )"
        >
            <MapIcon name="previous" />
        </button>
        <div class="track">
            <template v-for="( planet, i ) in stops" :key="planet.id">
                <button
                    type="button"
                    class="waypoint"
                    :data-waypoint="planet.id"
                    :aria-label="'Stop ' + ( i + 1 ) + ' · ' + planet.id + ' · ' + planet.name"
                    :aria-current="i === route.step ? 'step' : undefined"
                    :title="planet.name + ' · ' + planet.paper.year"
                    :style="{ '--tint': planet.color }"
                    @click="jump( i )"
                >
                    {{ planet.id }}
                </button>
                <button
                    v-if="legs[ i ]"
                    class="leg"
                    type="button"
                    :data-leg="i + 1"
                    :title="legs[ i ].label"
                    :aria-label="legs[ i ].label"
                    @click="emit( 'visit', routePath( legs[ i ].links[ 0 ] ) )"
                >
                    <svg
                        v-for="link in legs[ i ].links"
                        :key="link.id"
                        viewBox="0 0 34 10"
                        width="34"
                        height="10"
                        fill="none"
                        :stroke="lanes[ link.type ].color"
                        stroke-width="1.8"
                        preserveAspectRatio="none"
                        aria-hidden="true"
                    >
                        <path d="M1 5H33" :stroke-dasharray="lanes[ link.type ].dash" />
                        <path v-if="relationTypes[ link.type ].directed" d="M27 1 33 5 27 9" />
                    </svg>
                </button>
            </template>
        </div>
        <button
            class="move-stop"
            type="button"
            title="Next paper on this path"
            aria-label="Next stop"
            :disabled="route.step + 1 === stops.length"
            @click="jump( route.step + 1 )"
        >
            <MapIcon name="next" />
        </button>
    </nav>
</template>

<style scoped>
.reading-stops,
.track {
    display: flex;
    align-items: center;
    justify-content: safe center;
    min-width: 0;
}
.reading-stops {
    flex: 1;
    gap: 7px;
}
.track {
    overflow-x: auto;
    overscroll-behavior: contain;
    scrollbar-width: thin;
    padding: 4px;
}
.reading-stops .waypoint {
    padding: 2px 6px;
    font: 600 13px var(--star-mono);
    color: var(--tint);
    border: 1px solid color-mix(in srgb, var(--tint) 40%, transparent);
    min-width: 39px;
    background-color: #07192b;
}
.reading-stops .waypoint[aria-current='step'] {
    background: var(--tint);
    color: #040c19;
    border-color: var(--tint);
    box-shadow: 0 0 12px color-mix(in srgb, var(--tint) 35%, transparent);
}
.reading-stops .leg {
    flex-direction: column;
    padding: 0 4px;
    gap: 1px;
    width: 49px;
    min-width: 24px;
}
.leg svg {
    width: 100%;
    max-width: 34px;
}
.reading-stops .move-stop {
    padding: 0;
    width: 32px;
    flex: none;
}
.move-stop:disabled {
    opacity: 0.4;
}
@media (max-width: 820px) {
    .reading-stops {
        width: 100%;
        flex: none;
        order: -1;
    }
}
@media (max-width: 540px) {
    .reading-stops .waypoint {
        font-size: 12px;
        padding-inline: 3px;
        min-width: 30px;
        min-height: 34px;
    }
    .reading-stops .leg {
        padding-inline: 2px;
        min-width: 24px;
    }
}
@media (max-width: 430px) {
    .reading-stops {
        width: calc(100% + 18px);
        margin-inline: -9px;
    }
    .reading-stops .move-stop {
        display: none;
    }
}
</style>
