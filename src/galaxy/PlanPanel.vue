<script setup>
import { computed, onMounted, ref } from 'vue';
import { relationTypes } from '../paper-relations.js';
import { countLabel, lanes } from './atlas.js';
import { stopCount } from './flightPlan.js';
import { addStopPath, flyPath, planPath, planetPath, routePath } from './location.js';
import MapIcon from './MapIcon.vue';

const { view, atlas, peer } = defineProps( { view: Object, atlas: Object, peer: String } );
const emit = defineEmits( [ 'visit', 'preview' ] );
const strip = ref( null );
const plan = computed( () => view.plan );
const stops = computed( () => plan.value.trace.ids );
const legs = computed( () => plan.value.trace.legs );
const current = computed( () => view.planet );
const choices = computed( () => view.neighbors.total );
const nextStops = ( id, before = plan.value.before ) =>
    stopCount( atlas, id, plan.value.filters, stops.value, before );
const sides = computed( () => [
    { before: true, label: 'Before', id: plan.value.from, count: nextStops( plan.value.from, true ) },
    { before: false, label: 'After', id: plan.value.to, count: nextStops( plan.value.to, false ) },
] );
function edit( ids ) {
    emit( 'visit', planPath( ids, plan.value.filters, plan.value.before ) );
}
onMounted( () => {
    if ( strip.value && !plan.value.before ) strip.value.scrollLeft = strip.value.scrollWidth;
} );
function show( planet ) {
    emit( 'visit', planetPath( planet ) );
}
</script>

<template>
    <div class="plan">
        <template v-if="!legs.length">
            <label>
                Start with one paper
                <select
                    aria-label="Start with one paper"
                    :value="current.id"
                    @change="edit( [ $event.target.value ] )"
                >
                    <optgroup v-for="area in atlas.systems" :key="area.name" :label="area.name">
                        <option v-for="p in area.planets" :key="p.id" :value="p.id">
                            {{ p.id }} · {{ p.name }} · {{ p.paper.year }}
                        </option>
                    </optgroup>
                </select>
            </label>
        </template>
        <template v-else>
            <div ref="strip" class="plan-stops" aria-label="Planned stops" role="group">
                <template v-for="( id, i ) in stops" :key="id">
                    <MapIcon v-if="i" name="next" />
                    <button
                        type="button"
                        :aria-current="id === current.id ? 'step' : undefined"
                        :aria-label="
                            'Open stop ' + ( i + 1 ) + ', ' + id + ' · ' + atlas.items.get( id ).title
                        "
                        :title="atlas.items.get( id ).title"
                        :style="{ color: atlas.planets.get( id ).color }"
                        :data-plan-stop="id"
                        @click="show( atlas.planets.get( id ) )"
                    >
                        {{ id }}
                    </button>
                </template>
            </div>
            <div class="plan-actions">
                <button
                    type="button"
                    data-undo-stop
                    class="action secondary"
                    @click="edit( plan.before ? stops.slice( 1 ) : stops.slice( 0, -1 ) )"
                >
                    Remove {{ current.id }}
                </button>
                <button
                    type="button"
                    data-fly-plan
                    class="action"
                    @click="emit( 'visit', flyPath( plan ) )"
                >
                    <MapIcon name="flight" />
                    Fly {{ countLabel( legs.length, 'step' ) }}
                </button>
            </div>
        </template>
        <div class="mode-tabs plan-sides" role="group" aria-label="Where to add a stop">
            <button
                v-for="side in sides"
                :key="side.label"
                type="button"
                :aria-pressed="side.before === plan.before"
                :data-plan-side="side.label.toLowerCase()"
                @click="emit( 'visit', planPath( stops, plan.filters, side.before ) )"
            >
                {{ side.label }} {{ side.id }}
                <span>{{ side.count }}</span>
            </button>
        </div>
        <h2 class="sr-only" role="status">
            {{ countLabel( choices, 'choice' ) }} {{ plan.before ? 'before' : 'after' }}
            {{ current.id }}
        </h2>
        <p class="subtle" v-if="choices">
            Select an outer planet to add it {{ plan.before ? 'before' : 'after' }}
            {{ current.id }}. The numbers show how many choices you will have next.
        </p>
        <p class="subtle" v-else-if="plan.hidden">
            Your filters hide all remaining choices. Select another link type below.
        </p>
        <p class="subtle" v-else-if="sides.some( ( side ) => side.count )">
            No more stops {{ plan.before ? 'before' : 'after' }} {{ current.id }}. Select
            {{ plan.before ? 'After ' + plan.to : 'Before ' + plan.from }} to add a stop.
        </p>
        <p class="subtle" v-else-if="legs.length">
            No more stops with these filters. You can fly this route or remove a stop.
        </p>
        <p class="subtle" v-else>No link connects this paper to another paper on this map.</p>
        <details v-if="legs.length" class="plan-review">
            <summary>Review steps and sources</summary>
            <div v-for="( leg, i ) in legs" :key="leg.from" class="plan-leg">
                <button
                    type="button"
                    :data-start-leg="i + 1"
                    @click="emit( 'visit', flyPath( plan, i ) )"
                >
                    <MapIcon name="flight" />
                    {{ i + 1 }} · Fly from {{ leg.from }} to {{ leg.to }}
                </button>
                <button
                    v-for="link in leg.links"
                    type="button"
                    :key="link.id"
                    :style="{ color: lanes[ link.type ].color }"
                    :data-plan-record="link.id"
                    @click="emit( 'visit', routePath( link ) )"
                >
                    {{ relationTypes[ link.type ].label }}
                    {{ link.from }} {{ relationTypes[ link.type ].directed ? '→' : '—' }}
                    {{ link.to }}
                    <MapIcon name="next" />
                </button>
            </div>
        </details>
        <div v-for="group in view.neighbors.groups" :key="group.system.name" class="choices">
            <h3 :style="{ color: group.system.color }">{{ group.system.name }}</h3>
            <button
                v-for="{ planet, links } in group.rows"
                type="button"
                :key="planet.id"
                :data-add-stop="planet.id"
                :class="{ 'in-view': peer === planet.id }"
                :title="planet.paper.title"
                @click="emit( 'visit', addStopPath( plan, planet.id ) )"
                @pointerenter="$event.pointerType !== 'touch' && emit( 'preview', 'p-' + planet.id )"
                @pointerleave="emit( 'preview', '' )"
                @focus="emit( 'preview', 'p-' + planet.id )"
                @blur="emit( 'preview', '' )"
            >
                <b :style="{ color: group.system.color }">{{ planet.id }}</b>
                <span>
                    {{ planet.name }}
                    <small>
                        {{ planet.paper.year }}
                        <span
                            v-for="link in links"
                            :key="link.id"
                            :style="{ color: lanes[ link.type ].color }"
                        >
                            {{ relationTypes[ link.type ].label }}
                        </span>
                    </small>
                </span>
                <span class="onward">
                    <span class="sr-only">Next choices</span>
                    {{ nextStops( planet.id ) }}
                </span>
                <MapIcon name="plus" />
            </button>
        </div>
        <p class="subtle rules">
            Use each paper once. Follow the arrows for citations and frameworks. You can follow the
            other links in either direction.
            <template v-if="plan.locked.size">A step in this plan needs each locked type.</template>
        </p>
        <slot />
    </div>
</template>

<style scoped>
.plan {
    font-size: 14px;
}
.plan label {
    font-weight: 620;
}
.plan select {
    display: block;
    margin-top: 7px;
    width: 100%;
    min-width: 0;
    min-height: 40px;
    padding: 7px;
    background-color: #0e2134;
    border: 1px solid var(--star-edge);
    text-overflow: ellipsis;
    color: inherit;
    font-size: 14px;
}
.plan-stops,
.plan-actions,
.plan-leg button,
.choices button,
small {
    display: flex;
    align-items: center;
    gap: 8px;
}
.plan-stops {
    flex-wrap: wrap;
    gap: 3px;
    margin-bottom: 10px;
}
.plan-stops button {
    min-height: 35px;
    min-width: 36px;
    padding: 5px 9px;
    font: bold 14px var(--star-mono);
    background: #061323;
    border: 1px solid var(--star-edge);
}
.plan-stops .map-icon {
    color: var(--star-muted);
    width: 14px;
}
.plan-stops button[aria-current] {
    background: #13334b;
    border-color: currentColor;
}
.plan-actions {
    display: grid;
    grid-template-columns: 0.85fr 1.15fr;
}
.plan-actions button {
    justify-content: center;
    padding-inline: 6px;
}
.plan-review {
    margin: 10px 0;
    color: var(--star-accent);
}
.plan-review summary {
    padding: 8px 0;
    cursor: pointer;
}
.plan :is(.plan-leg, .choices) button {
    width: 100%;
    text-align: left;
    min-height: 37px;
    color: var(--star-ink);
    background: transparent;
    border: none;
    font-size: 14px;
    padding: 6px;
}
.plan-leg button + button {
    color: var(--star-accent);
    padding-left: 28px;
}
.plan-leg button + button .map-icon {
    margin-left: auto;
}
.plan-leg {
    border-top: 1px solid var(--star-edge);
}
.plan h3 {
    margin: 16px 0 6px;
    font-size: 14px;
    line-height: 1.32;
}
.plan p {
    margin: 6px 0;
}
.plan .rules {
    margin-top: 16px;
}
.choices button {
    line-height: 1.4;
}
.choices b {
    flex: 0 0 3ch;
    font: bold 13px var(--star-mono);
}
.plan .choices button.in-view {
    background: #122a41;
}
small {
    gap: 2px 8px;
    flex-wrap: wrap;
    margin-top: 3px;
    color: var(--star-muted);
    font-size: 12px;
}
.onward {
    font: 13px var(--star-mono);
    color: var(--star-muted);
    margin-left: auto;
}
.choices .map-icon {
    color: var(--star-accent);
}
.plan .plan-sides {
    margin: 6px 0;
}
.plan .plan-sides button {
    min-height: 38px;
    font-size: 14px;
}
@media (max-height: 780px), (max-width: 700px) {
    .plan-stops {
        flex-wrap: nowrap;
        overflow-x: auto;
        overscroll-behavior: contain;
        scrollbar-width: thin;
        margin-bottom: 6px;
        padding: 3px;
    }
    .plan-stops > * {
        flex: none;
    }
}
</style>
