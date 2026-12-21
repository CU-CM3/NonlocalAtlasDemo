<script setup>
import { computed } from 'vue';
import { relationTypes } from '../paper-relations.js';
import { countLabel } from './atlas.js';
import { sharedCitations } from './citations.js';
import { citationPath, tracePath } from './location.js';
import { pathChoices } from './paths.js';
import MapIcon from './MapIcon.vue';

const { atlas, from, to, filters } = defineProps( {
    atlas: Object,
    from: String,
    to: String,
    filters: Set,
    includeCurrent: Boolean,
} );
const emit = defineEmits( [ 'visit' ] );
const choices = computed( () =>
    pathChoices( atlas.links, from, to, filters ).map( ( choice ) => ( {
        ...choice,
        address: tracePath( choice.from, choice.to, choice.enabled ),
        labels: choice.added.map( ( key ) => relationTypes[ key ].label ).join( ' + ' ),
    } ) ),
);
const citations = computed( () => {
    const { references, citing } = sharedCitations( atlas, from, to );
    return [
        { mode: 'references', n: references.length, name: 'Common references' },
        { mode: 'citing', n: citing.length, name: 'Papers that cite both' },
    ].filter( ( group ) => group.n );
} );
</script>

<template>
    <div class="paper-options">
        <p v-if="!choices.length">
            This map has no path in either direction, even with all link types.
        </p>
        <template v-else>
            <p v-if="filters && choices[ 0 ].from !== from">
                Only the reverse direction has a path in this map.
            </p>
            <h4 v-if="choices[ 0 ].added.length">Fewest filter changes</h4>
            <h4 v-else-if="!filters || includeCurrent">Paths through other papers</h4>
            <button
                v-for="choice in choices"
                v-show="!filters || includeCurrent || choice.added.length"
                type="button"
                :key="choice.address"
                :data-path-option="choice.address"
                @click="emit( 'visit', choice.address )"
            >
                <MapIcon name="path" />
                <span>
                    <strong v-if="choice.labels">Add {{ choice.labels }}</strong>
                    {{ choice.from }} to {{ choice.to }} · {{ countLabel( choice.distance, 'step' ) }}
                </span>
                <MapIcon name="next" />
            </button>
        </template>
        <template v-if="citations.length">
            <h4>All citations in this map</h4>
            <button
                v-for="{ mode, name, n } in citations"
                type="button"
                :key="mode"
                :data-common="mode"
                @click="emit( 'visit', citationPath( from, to, mode ) )"
            >
                <MapIcon name="citations" />
                <span>{{ name }} · {{ n }}</span>
                <MapIcon name="next" />
            </button>
            <p>Two papers can share a citation without a path between them.</p>
        </template>
        <p v-else-if="!choices.length">
            No paper in this map cites both papers. They have no common reference in this map.
        </p>
    </div>
</template>

<style scoped>
.paper-options {
    font-size: 13px;
    margin: 12px 0;
}
.paper-options p {
    color: var(--star-muted);
    margin: 7px 0;
}
.paper-options button {
    display: flex;
    align-items: center;
    gap: 10px;
    color: var(--star-ink);
    background: #10273a;
    border: 1px solid var(--star-edge);
    width: 100%;
    margin: 6px 0;
    padding: 9px 10px;
    text-align: left;
    line-height: 1.35;
}
.paper-options button:hover {
    background: #1c3d55;
}
.paper-options strong {
    display: block;
    color: var(--star-accent);
    font-size: 14px;
    margin-bottom: 2px;
}
.map-icon {
    color: var(--star-accent);
    width: 16px;
}
.map-icon:last-child {
    margin-left: auto;
}
</style>
