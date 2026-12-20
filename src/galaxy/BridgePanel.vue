<script setup>
import { computed } from 'vue';
import { groupReading } from '../paper-group-connections.js';
import { bridgePath, systemPath } from './location.js';
import { countLabel } from './atlas.js';
import { directions } from './bridge.js';
import MapIcon from './MapIcon.vue';

const { atlas, view, notes } = defineProps( { atlas: Object, view: Object, notes: Array } );
const emit = defineEmits( [ 'visit' ] );
const group = computed( () => view.bridge );
const reading = computed( () => {
    const links = group.value.visible;
    if ( links.length ) return groupReading( links, notes, atlas.items );
} );
const description = {
    forward: 'from A to B',
    reverse: 'from B to A',
    undirected: 'without arrows',
    all: 'between these systems',
};
function toggle( choice ) {
    const direction = group.value.direction === choice ? 'all' : choice;
    emit( 'visit', bridgePath( view.system, view.second, view.filters, direction ) );
}
function label( choice ) {
    const count = countLabel( group.value.flow[ choice ], 'link' );
    return directions[ choice ] + ' · ' + count + ' ' + description[ choice ];
}
</script>

<template>
    <div class="bridge-names">
        <button
            v-for="( { system }, i ) in group.sides"
            :key="system.name"
            type="button"
            :style="{ color: system.color }"
            @click="emit( 'visit', systemPath( system ) )"
        >
            <b>{{ i ? 'B' : 'A' }}</b>
            {{ system.name }}
            <MapIcon name="next" />
        </button>
    </div>
    <template v-if="group.count">
        <dl class="directions" aria-label="Filter by direction">
            <div
                v-for="( name, choice ) in directions"
                :key="choice"
                :class="{ selected: group.direction === choice }"
            >
                <dt>
                    <button
                        type="button"
                        :data-flow-filter="choice"
                        :aria-label="label( choice )"
                        :aria-pressed="group.direction === choice"
                        :disabled="!group.flow[ choice ] && group.direction !== choice"
                        @click="toggle( choice )"
                    >
                        {{ name }}
                    </button>
                </dt>
                <dd>{{ group.flow[ choice ] }}</dd>
            </div>
        </dl>
        <p class="subtle">
            <template v-if="group.direction === 'all'">
                Each planet has a link to the other system. Select a count to filter by direction.
            </template>
            <template v-else>Select the same count again to show all directions.</template>
            The planets keep their positions.
        </p>
        <details v-if="reading">
            <summary>{{ reading.title }}</summary>
            <p>{{ reading.summary }}</p>
        </details>
        <p class="subtle" role="status">
            {{ countLabel( group.visible.length, 'link' ) }} {{ description[ group.direction ] }}
            <template v-if="!group.visible.length">match the current filters.</template>
        </p>
    </template>
    <p v-else class="subtle">
        The current paper selection has no links between these systems. Select a star to see its
        papers.
    </p>
</template>

<style scoped>
.bridge-names {
    margin-bottom: 10px;
}
.bridge-names button {
    display: flex;
    align-items: center;
    gap: 10px;
    width: 100%;
    padding: 8px 0;
    text-align: left;
    background: transparent;
    border: none;
}
.bridge-names b {
    font: 600 13px var(--star-mono);
}
.bridge-names .map-icon {
    margin-left: auto;
}
.directions {
    display: grid;
    grid-template-columns: 1fr 1fr 1.24fr;
    margin: 0 0 10px;
    gap: 5px;
    text-align: center;
}
.directions > div {
    position: relative;
    min-height: 52px;
    border-radius: 5px;
    border: 1px solid var(--star-edge);
    background: #091727;
}
.directions button {
    position: absolute;
    inset: 0;
    padding: 5px 0 27px;
    border: 0;
    background: transparent;
    font-size: 12px;
    color: var(--star-muted);
}
.directions button:disabled {
    cursor: default;
}
.directions dd {
    margin: 25px 0 0;
    font: 600 15px var(--star-mono);
    pointer-events: none;
}
.directions .selected {
    background: #103750;
    border-color: var(--star-accent);
    box-shadow: inset 0 -3px var(--star-accent);
}
.selected button,
.selected dd {
    color: #fff;
}
.selected dd::before {
    content: '✓';
    font-size: 12px;
    position: absolute;
    right: calc(50% + 13px);
    color: var(--star-accent);
}
</style>
