<script setup>
import { computed } from 'vue';
import { countLabel, types } from './atlas.js';
import { neighborPath, planPath, planetPath } from './location.js';
import { stopCount } from './flightPlan.js';
import MapIcon from './MapIcon.vue';
import RouteList from './RouteList.vue';

const { view, peer, atlas, enabled } = defineProps( {
    view: Object,
    peer: String,
    atlas: Object,
    enabled: Set,
} );
const emit = defineEmits( [ 'visit', 'preview' ] );
const map = computed( () => view.neighbors );
const arrive = computed( () => !stopCount( atlas, view.planet.id, enabled ) );
const filtered = computed(
    () => view.area || view.direction !== 'all' || enabled.size < types.length,
);
const directions = computed( () => ( {
    all: 'All',
    out: 'From ' + view.planet.id,
    in: 'To ' + view.planet.id,
    shared: 'Undirected',
} ) );
function change( direction, area ) {
    emit( 'visit', neighborPath( view.planet, enabled, direction, area ) );
}
</script>

<template>
    <div class="neighbor-filters" role="group" aria-label="Link direction">
        <button
            v-for="( label, key ) in directions"
            :key="key"
            type="button"
            :data-direction="key"
            :aria-pressed="view.direction === key"
            @click="change( key, view.area )"
        >
            {{ label }}
            <span>{{ map.counts[ key ] }}</span>
        </button>
    </div>
    <select
        aria-label="System of the other paper"
        :value="view.area?.name || ''"
        @change="change( view.direction, atlas.areas.get( $event.target.value ) )"
    >
        <option value="">All systems · {{ countLabel( map.total, 'paper' ) }}</option>
        <option v-for="{ system, rows } in map.areas" :key="system.name" :value="system.name">
            {{ system.name }} · {{ rows.length }}
        </option>
    </select>
    <div class="total">
        <span role="status">
            {{ countLabel( map.links.length, 'link' ) }} · {{ countLabel( map.rows.length, 'paper' ) }}
        </span>
        <button
            v-if="filtered"
            type="button"
            class="reset"
            @click="emit( 'visit', neighborPath( view.planet ) )"
        >
            Reset filters
        </button>
    </div>
    <button
        v-if="view.direction === 'all' && !view.area && map.total"
        type="button"
        class="action secondary start-plan"
        @click="emit( 'visit', planPath( [ view.planet.id ], enabled, arrive ) )"
    >
        <MapIcon name="flight" />
        Plan a flight {{ arrive ? 'to' : 'from' }} {{ view.planet.id }}
        <MapIcon name="next" />
    </button>
    <p v-if="!map.links.length" class="subtle">
        {{
            filtered
                ? 'No links match the current filters.'
                : 'This map has no links for this paper.'
        }}
    </p>
    <section
        v-for="{ system, rows } in map.groups"
        :key="system.name"
        :style="{ '--area': system.color }"
    >
        <h3>
            {{ system.name }}
            <span>{{ rows.length }}</span>
        </h3>
        <div
            v-for="{ planet, links } in rows"
            :key="planet.id"
            :data-neighbor="planet.id"
            :class="{ lit: peer === planet.id }"
        >
            <div
                class="peer"
                @pointerenter="$event.pointerType !== 'touch' && emit( 'preview', 'p-' + planet.id )"
                @pointerleave="emit( 'preview', '' )"
                @focusin="emit( 'preview', 'p-' + planet.id )"
                @focusout="emit( 'preview', '' )"
            >
                <button
                    type="button"
                    class="peer-title"
                    :data-surface="planet.id"
                    :title="'Open the surface of ' + planet.id"
                    @click="emit( 'visit', planetPath( planet ) )"
                >
                    <b>{{ planet.id }}</b>
                    {{ planet.name }}
                    <small>{{ planet.paper.year }}</small>
                </button>
                <button
                    type="button"
                    class="icon-button"
                    :data-center="planet.id"
                    :title="'Center the map on ' + planet.id"
                    :aria-label="'Center the map on ' + planet.id"
                    @click="emit( 'visit', neighborPath( planet, enabled ) )"
                >
                    <MapIcon name="focus" />
                </button>
            </div>
            <RouteList
                compact
                :atlas="atlas"
                :links="links"
                :focus-id="view.planet.id"
                @visit="emit( 'visit', $event )"
                @preview="emit( 'preview', $event )"
            />
        </div>
    </section>
</template>

<style scoped>
.start-plan {
    width: 100%;
}
.neighbor-filters {
    display: grid;
    grid-template-columns: 0.7fr 1.2fr 1fr 1.3fr;
    margin: 4px 0 12px;
    gap: 3px;
}
button {
    background: none;
    border: none;
    color: inherit;
    font-size: inherit;
}
.neighbor-filters button {
    font-size: 12px;
    color: var(--star-muted);
    padding: 6px 2px;
    border: 1px solid transparent;
    line-height: 1.4;
}
.neighbor-filters span {
    display: block;
    margin-top: 4px;
    font: 600 14px var(--star-mono);
}
.neighbor-filters [aria-pressed='true'] {
    color: var(--star-accent);
    border-color: #93defc55;
    background: #64bcff14;
}
select {
    width: 100%;
    min-width: 0;
    color: var(--star-ink);
    font: inherit;
    font-size: 13px;
    min-height: 39px;
    padding: 5px 8px;
    border-radius: 5px;
    border: 1px solid var(--star-edge);
    background-color: #0e2134;
    text-overflow: ellipsis;
}
.total,
h3,
.peer {
    display: flex;
    justify-content: space-between;
    align-items: center;
    gap: 8px;
}
.total {
    font-size: 13px;
    min-height: 37px;
    color: var(--star-muted);
}
.reset {
    color: var(--star-accent);
    min-height: 32px;
}
h3 {
    font-size: 14px;
    color: var(--area);
    margin: 14px 0 5px;
    padding-left: 9px;
    border-left: 2px solid;
}
h3 span,
b,
small {
    font: 600 12px var(--star-mono);
}
[data-neighbor] {
    padding-block: 7px;
    border-bottom: 1px solid var(--star-edge);
}
.peer-title {
    flex: 1;
    font-size: 14px;
    line-height: 1.35;
    font-weight: 550;
    text-align: left;
    padding: 6px 4px;
    min-height: 36px;
}
.peer-title b {
    color: var(--area);
    margin-right: 5px;
}
small {
    color: var(--star-muted);
    font-weight: 400;
    margin-left: 4px;
}
.peer .icon-button {
    color: var(--star-muted);
}
.lit {
    background-color: color-mix(in srgb, var(--area) 8%, transparent);
    box-shadow: inset 2px 0 var(--area);
}
</style>
