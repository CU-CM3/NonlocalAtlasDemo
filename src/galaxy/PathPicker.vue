<script setup>
import { computed, ref } from 'vue';
import { relationTypes } from '../paper-relations.js';
import { countLabel, lanes, types } from './atlas.js';
import { comparePath, flyPath, planPath, resultPathHref, tracePath } from './location.js';
import { resultGraph } from './resultPaths.js';
import { reachablePapers } from './paths.js';
import MapIcon from './MapIcon.vue';

const { atlas, view, enabled, compare } = defineProps( {
    atlas: Object,
    view: Object,
    enabled: Set,
    compare: Boolean,
} );
const emit = defineEmits( [ 'visit', 'switch' ] );
const path = view.resultPath;
const from = ref(
    view.pinned?.[ 0 ] ||
        view.planet?.id ||
        view.from ||
        view.link?.from ||
        path?.start.planet.id ||
        '',
);
const to = ref(
    view.pinned?.[ 1 ] ||
        view.to ||
        view.link?.to ||
        ( path && path.start.planet !== path.end.planet ? path.end.planet.id : '' ),
);
const origin = computed( () => {
    const index = resultGraph( atlas );
    const site =
        view.site ||
        view.linked?.origin.site ||
        view.mention?.from ||
        view.collection?.origin?.site;
    return index.bySite.get( site ) || index.first;
} );
const selected = ref( new Set( enabled ) );
const reachable = computed( () => {
    const links = atlas.links.filter( ( link ) => selected.value.has( link.type ) );
    return reachablePapers( links, from.value );
} );
const canFly = computed(
    () => !compare && !!to.value && from.value !== to.value && reachable.value.has( to.value ),
);
const edit = computed(
    () =>
        !!view.trace?.legs.length &&
        from.value === view.from &&
        to.value === view.to &&
        view.filters?.size === selected.value.size &&
        [ ...selected.value ].every( ( key ) => view.filters.has( key ) ),
);
function plan() {
    const stops = edit.value ? view.trace.ids : [ from.value ];
    emit( 'visit', planPath( stops, selected.value, edit.value && view.before ) );
}
function optionForPapers() {
    return edit.value && !view.custom ? view.option : 1;
}
function fly() {
    if ( !canFly.value ) return;
    const option = optionForPapers();
    emit( 'visit', flyPath( { from: from.value, to: to.value, filters: selected.value, option } ) );
}
function distance( id ) {
    const record = reachable.value.get( id );
    return record ? countLabel( record.distance, 'step' ) : 'No path';
}
function reverse() {
    [ from.value, to.value ] = [ to.value, from.value ];
}
function submit() {
    if ( !from.value || !to.value || from.value === to.value ) return;
    if ( compare ) {
        const retained = [ from.value, to.value ].map( ( id ) =>
            view.planet?.id === id
                ? view.site
                : view.ends?.find( ( end ) => end.planet.id === id )?.current ||
                  path?.nodes.find(
                      ( row ) => row.planet.id === id && ( row === path.start || row === path.end ),
                  )?.site,
        );
        emit( 'visit', comparePath( from.value, to.value, retained ) );
    } else if ( selected.value.size )
        emit( 'visit', tracePath( from.value, to.value, selected.value, optionForPapers() ) );
}
</script>

<template>
    <form class="path-picker" @submit.prevent="submit">
        <div class="objectives" role="group" aria-label="What to do with the papers">
            <button type="button" :aria-pressed="!compare" @click="emit( 'switch', 'path' )">
                <MapIcon name="path" />
                Find a path
            </button>
            <button type="button" :aria-pressed="compare" @click="emit( 'switch', 'compare' )">
                <MapIcon name="compare" />
                Compare
            </button>
        </div>
        <p v-if="compare">
            View two surfaces side by side. You can compare any two papers, even if the Atlas has no
            link between them.
        </p>
        <p v-else>
            Find a shortest path through the papers on this map. Follow the arrows for citations and
            frameworks. You can follow the other links in either direction.
        </p>
        <label>
            {{ compare ? 'Left paper' : 'Start paper' }}
            <select v-model="from" autofocus required>
                <option value="" disabled>Select the first paper</option>
                <optgroup v-for="system in atlas.systems" :key="system.name" :label="system.name">
                    <option
                        v-for="planet in system.planets"
                        :key="planet.id"
                        :value="planet.id"
                        :disabled="planet.id === to"
                    >
                        {{ planet.id }} · {{ planet.name }} ({{ planet.paper.year }})
                    </option>
                </optgroup>
            </select>
        </label>
        <button type="button" class="reverse" @click="reverse" :disabled="!from && !to">
            <MapIcon name="reverse" />
            Swap papers
        </button>
        <label>
            {{ compare ? 'Right paper' : 'End paper' }}
            <select v-model="to" required>
                <option value="" disabled>Select the last paper</option>
                <optgroup v-for="system in atlas.systems" :key="system.name" :label="system.name">
                    <option
                        v-for="planet in system.planets"
                        :key="planet.id"
                        :value="planet.id"
                        :disabled="planet.id === from"
                    >
                        {{ planet.id }} · {{ planet.name }}
                        {{
                            compare
                                ? '(' + planet.paper.year + ')'
                                : from && from !== planet.id
                                  ? ' · ' + distance( planet.id )
                                  : ''
                        }}
                    </option>
                </optgroup>
            </select>
        </label>
        <fieldset v-if="!compare">
            <legend>Links to use in this path</legend>
            <label v-for="type in types" :key="type">
                <input
                    type="checkbox"
                    v-model="selected"
                    :value="type"
                    :style="{ accentColor: lanes[ type ].color }"
                />
                {{ relationTypes[ type ].label }}
            </label>
        </fieldset>
        <p v-if="!compare" role="status" class="subtle">
            <template v-if="!selected.size">Select at least one link type.</template>
            <template v-else-if="from && to && !reachable.has( to )">
                No path follows these links. Swap the papers or change the link types.
            </template>
            <template v-else-if="from">
                {{ countLabel( reachable.size - 1, 'paper' ) }} reachable from {{ from }}.
            </template>
        </p>
        <div class="paper-actions">
            <button
                class="action"
                type="submit"
                :disabled="!from || !to || ( !compare && !selected.size )"
            >
                {{ compare ? 'Compare papers' : 'Show path' }}
                <MapIcon name="next" />
            </button>
            <button v-if="canFly" class="action fly-picker" type="button" @click="fly">
                <MapIcon name="flight" />
                Fly path
            </button>
        </div>
        <button
            v-if="!compare && from"
            type="button"
            class="action secondary"
            data-plan-picker
            @click="plan"
        >
            <MapIcon name="flight" />
            {{ edit ? 'Edit stops on the map' : 'Choose stops from ' + from }}
            <MapIcon name="next" />
        </button>
        <button
            v-if="!compare && !path && origin"
            type="button"
            class="action secondary"
            data-result-path
            @click="emit( 'visit', resultPathHref( origin.site ) )"
        >
            <MapIcon name="path" />
            Find a path between results
            <MapIcon name="next" />
        </button>
    </form>
</template>

<style scoped>
.objectives {
    display: flex;
    gap: 4px;
    margin-bottom: 14px;
}
.objectives button {
    flex: 1;
    display: flex;
    align-items: center;
    justify-content: center;
    border: 1px solid var(--star-edge);
    background: transparent;
    color: var(--star-muted);
    gap: 6px;
    font-size: 14px;
    min-height: 40px;
}
.objectives button[aria-pressed='true'] {
    color: var(--star-accent);
    border-color: var(--star-accent);
    background: #102f46;
}
.path-picker {
    padding: 0 20px 20px;
    overflow-y: auto;
    overscroll-behavior: contain;
}
p {
    margin: 0 0 14px;
    color: #cadae6;
}
label {
    display: block;
    font-size: 14px;
}
select {
    display: block;
    width: 100%;
    min-height: 42px;
    padding: 7px 10px;
    margin-top: 6px;
    color: inherit;
    background-color: #112339;
    border: 1px solid var(--star-edge);
    border-radius: 6px;
    font-size: 15px;
    text-overflow: ellipsis;
}
.reverse {
    display: flex;
    align-items: center;
    gap: 8px;
    margin: 5px 0 -10px auto;
    color: var(--star-accent);
    background: none;
    border: none;
    padding: 6px;
}
fieldset {
    display: grid;
    grid-template-columns: repeat(auto-fit, minmax(min(100%, 174px), 1fr));
    padding: 0;
    margin: 16px 0 12px;
    border: 0;
    min-width: 0;
}
legend {
    padding: 0 0 6px;
}
fieldset label {
    display: flex;
    align-items: center;
    min-height: 34px;
    gap: 8px;
}
input {
    width: 16px;
    height: 16px;
    margin: 0;
}
.path-picker .action {
    width: 100%;
    margin-top: 14px;
    border: none;
}
.paper-actions {
    display: flex;
    gap: 8px;
}
.paper-actions .fly-picker {
    color: #ffdda8;
    border: 1px solid #ffda8f5c;
    background: #503b23a8;
}
.paper-actions .fly-picker:hover {
    color: #ffedcc;
    background: #503b23;
}
.paper-actions .action {
    padding-inline: 6px;
}
</style>
