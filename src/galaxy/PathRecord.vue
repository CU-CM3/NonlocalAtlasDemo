<script setup>
import { computed } from 'vue';
import { relationTypes } from '../paper-relations.js';
import { countLabel, lanes } from './atlas.js';
import { reachablePapers } from './paths.js';
import { flyPath, planPath, planetPath, routePath, tracePath } from './location.js';
import MapIcon from './MapIcon.vue';
import PaperAlternatives from './PaperAlternatives.vue';

const { atlas, view } = defineProps( { atlas: Object, view: Object } );
const emit = defineEmits( [ 'visit', 'preview', 'pick' ] );
const stops = computed( () => view.trace.ids.map( ( id ) => atlas.planets.get( id ) ) );
const reverse = computed( () => {
    if ( view.trace.count ) return;
    const links = atlas.links.filter( ( link ) => view.filters.has( link.type ) );
    return reachablePapers( links, view.to ).get( view.from )?.distance;
} );
function alternative( offset ) {
    const { from, to, filters, option, trace } = view;
    const next = ( ( option - 1 + offset + trace.count ) % trace.count ) + 1;
    emit( 'visit', tracePath( from, to, filters, next ) );
}
</script>

<template>
    <h2>Path from {{ view.from }} to {{ view.to }}</h2>
    <div class="path-actions">
        <button type="button" @click="emit( 'pick' )">
            <MapIcon name="path" />
            Change papers
        </button>
        <button
            v-if="view.trace.count"
            type="button"
            class="fly-path"
            @click="emit( 'visit', flyPath( view ) )"
        >
            <MapIcon name="flight" />
            Fly path
        </button>
        <button
            type="button"
            :data-reverse-steps="reverse"
            @click="emit( 'visit', tracePath( view.to, view.from, view.filters ) )"
        >
            <MapIcon name="reverse" />
            Reverse
            <template v-if="reverse">· {{ countLabel( reverse, 'step' ) }}</template>
        </button>
    </div>
    <slot />
    <div v-if="view.trace.count" class="alternatives" role="status">
        <strong>{{ countLabel( view.trace.legs.length, 'step' ) }}</strong>
        <template v-if="view.trace.count > 1">
            <button
                class="icon-button"
                aria-label="Previous shortest path"
                @click="alternative( -1 )"
            >
                <MapIcon name="previous" />
            </button>
            Path {{ view.option }} of {{ view.trace.count }}
            <button class="icon-button" aria-label="Next shortest path" @click="alternative( 1 )">
                <MapIcon name="next" />
            </button>
        </template>
        <span v-else>Shortest path</span>
    </div>
    <template v-else>
        <p role="status">
            No path connects {{ view.from }} to {{ view.to }} with the selected links.
        </p>
        <PaperAlternatives
            :atlas="atlas"
            :from="view.from"
            :to="view.to"
            :filters="view.filters"
            @visit="emit( 'visit', $event )"
        />
    </template>
    <button
        v-if="view.trace.count"
        type="button"
        class="action read-path"
        @click="emit( 'visit', planetPath( stops[ 0 ] ) )"
    >
        <MapIcon name="book" />
        Read along this path
    </button>
    <button
        v-if="view.trace.count"
        type="button"
        class="action secondary edit-plan"
        @click="emit( 'visit', planPath( view.trace.ids, view.filters ) )"
    >
        <MapIcon name="flight" />
        Edit stops on the map
    </button>
    <ol class="stops">
        <li v-for="( planet, i ) in stops" :key="planet.id">
            <button
                type="button"
                class="stop"
                :style="{ '--tint': planet.color }"
                :data-stop="planet.id"
                @click="emit( 'visit', planetPath( planet ) )"
                @pointerenter="$event.pointerType !== 'touch' && emit( 'preview', 'p-' + planet.id )"
                @pointerleave="emit( 'preview', '' )"
                @focus="emit( 'preview', 'p-' + planet.id )"
                @blur="emit( 'preview', '' )"
            >
                <span v-if="view.trace.count">{{ i + 1 }}</span>
                <span v-else class="endpoint" aria-hidden="true"></span>
                <span>
                    {{ planet.name }}
                    <small>{{ planet.id }} · {{ planet.paper.year }}</small>
                </span>
                <MapIcon name="next" />
            </button>
            <div class="step-links" v-if="view.trace.legs[ i ]">
                <button
                    v-for="link in view.trace.legs[ i ].links"
                    :key="link.id"
                    type="button"
                    :data-travel="link.id"
                    :style="{ '--lane': lanes[ link.type ].color }"
                    @pointerenter="
                        $event.pointerType !== 'touch' && emit( 'preview', 'r-' + link.id )
                    "
                    @pointerleave="emit( 'preview', '' )"
                    @focus="emit( 'preview', 'r-' + link.id )"
                    @blur="emit( 'preview', '' )"
                    @click="emit( 'visit', routePath( link ) )"
                >
                    <span>{{ relationTypes[ link.type ].label }}</span>
                    <small>
                        {{ link.from }} {{ relationTypes[ link.type ].directed ? '→' : '—' }}
                        {{ link.to }}
                    </small>
                    <MapIcon name="next" />
                </button>
            </div>
        </li>
    </ol>
    <p v-if="view.trace.count" class="subtle">
        Each step connects two papers. Parallel links count as one step. A path alone cannot
        establish a proof dependency.
    </p>
</template>

<style scoped>
.edit-plan {
    width: 100%;
}
.read-path {
    width: 100%;
    border: 0;
    margin-block: 10px;
}
.path-actions,
.alternatives,
.path-actions button,
.stops button {
    display: flex;
    align-items: center;
    gap: 8px;
}
.path-actions {
    flex-wrap: wrap;
    margin-block: 12px;
}
.path-actions button {
    font-size: 13px;
    color: var(--star-accent);
    padding: 7px 9px;
    background: transparent;
    border-color: var(--star-edge);
}
.alternatives {
    font-size: 13px;
    min-height: 36px;
    margin: 12px 0;
    color: var(--star-muted);
}
.alternatives strong {
    margin-right: auto;
    color: var(--star-ink);
}
.stops {
    margin: 12px 0;
    padding: 0;
    list-style: none;
}
.stops li + li:has(.endpoint) {
    margin-top: 6px;
}
.stop .endpoint::before {
    content: '';
    width: 10px;
    height: 10px;
    border-radius: 50%;
    background: var(--tint);
}
.stops button {
    width: 100%;
    text-align: left;
    padding: 8px;
    background: transparent;
    border: none;
    font-size: 14px;
}
.stops button.stop {
    border: 1px solid color-mix(in srgb, var(--tint) 30%, transparent);
    background-color: color-mix(in srgb, var(--tint) 7%, transparent);
    color: var(--star-ink);
}
.stop span:first-child {
    display: inline-grid;
    flex: none;
    place-items: center;
    color: var(--tint);
    border: 1px solid var(--tint);
    font: 600 13px var(--star-mono);
    border-radius: 50%;
    width: 26px;
    height: 26px;
}
.stops small {
    font: 12px/1.5 var(--star-mono);
    color: var(--star-muted);
}
.stop small {
    display: block;
}
.stop .map-icon,
.step-links small {
    margin-left: auto;
    white-space: nowrap;
}
.step-links {
    padding: 4px 0 4px 8px;
    margin-left: 22px;
    border-left: 1px dashed #86bedd87;
}
.step-links button {
    color: var(--lane);
    font-size: 13px;
}
</style>
