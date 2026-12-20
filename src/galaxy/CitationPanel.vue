<script setup>
import { computed } from 'vue';
import { citationPath, planetPath, routePath } from './location.js';
import MapIcon from './MapIcon.vue';

const { view } = defineProps( { view: Object } );
const emit = defineEmits( [ 'visit', 'preview' ] );
const groups = { references: 'Both cite', citing: 'Cite both' };
const list = computed( () => view.citations );
const planet = computed( () => list.value.current?.planet );
const sentence = computed( () => {
    const pair = view.from + ' and ' + view.to;
    const references = list.value.mode === 'references';
    if ( !planet.value )
        return references
            ? 'The Atlas lists no paper that ' + pair + ' both cite in this selection.'
            : 'The Atlas lists no paper that cites both ' + pair + ' in this selection.';
    return references
        ? pair + ' both cite ' + planet.value.id + '.'
        : planet.value.id + ' cites both ' + pair + '.';
} );
function select( mode, id ) {
    emit( 'visit', citationPath( view.from, view.to, mode, id ) );
}
function advance( delta ) {
    const { index, mode, rows } = list.value;
    select( mode, rows[ ( index + rows.length + delta ) % rows.length ].planet.id );
}
</script>

<template>
    <h2>{{ view.from }} and {{ view.to }}</h2>
    <div class="mode-tabs" role="group" aria-label="Citation direction">
        <button
            v-for="( label, mode ) in groups"
            :key="mode"
            type="button"
            :data-citations="mode"
            :aria-pressed="list.mode === mode"
            @click="list.mode !== mode && select( mode )"
        >
            {{ label }}
            <span>{{ list.groups[ mode ].length }}</span>
        </button>
    </div>
    <div class="citation-picker" v-if="planet">
        <button
            type="button"
            class="icon-button"
            aria-label="Previous paper"
            :disabled="list.rows.length < 2"
            @click="advance( -1 )"
        >
            <MapIcon name="previous" />
        </button>
        <select
            aria-label="Common paper"
            :value="planet.id"
            @change="select( list.mode, $event.target.value )"
        >
            <option v-for="{ planet: item } in list.rows" :key="item.id" :value="item.id">
                {{ item.id }} · {{ item.paper.year }} · {{ item.name }}
            </option>
        </select>
        <button
            type="button"
            class="icon-button"
            aria-label="Next paper"
            :disabled="list.rows.length < 2"
            @click="advance( 1 )"
        >
            <MapIcon name="next" />
        </button>
    </div>
    <p class="citation-summary" role="status">
        <span v-if="planet" aria-hidden="true">{{ list.index + 1 }} / {{ list.rows.length }}</span>
        {{ sentence }}
    </p>
    <template v-if="planet">
        <button
            type="button"
            class="citation-paper"
            :data-common="planet.id"
            :style="{ '--tone': planet.color }"
            @click="emit( 'visit', planetPath( planet ) )"
        >
            <span>
                <small>{{ planet.system }}</small>
                {{ planet.paper.title }}
            </span>
            <MapIcon name="next" />
        </button>
        <h3>Sources</h3>
        <button
            v-for="link in list.current.pairs.flat()"
            :key="link.id"
            class="citation-record"
            type="button"
            :data-travel="link.id"
            @pointerenter="$event.pointerType !== 'touch' && emit( 'preview', 'r-' + link.id )"
            @pointerleave="emit( 'preview', '' )"
            @focus="emit( 'preview', 'r-' + link.id )"
            @blur="emit( 'preview', '' )"
            @click="emit( 'visit', routePath( link ) )"
        >
            <span>
                <strong>{{ link.from }} → {{ link.to }}</strong>
                <small v-for="( source, i ) in link.sources" :key="i">{{ source.locator }}</small>
            </span>
            <MapIcon name="next" />
        </button>
    </template>
    <p class="subtle">
        Each arrow points to a cited paper. Only the citations in this selection count. A shared
        citation alone cannot establish a link between the two papers.
    </p>
</template>

<style scoped>
.citation-picker {
    display: grid;
    grid-template-columns: auto minmax(0, 1fr) auto;
    align-items: center;
    gap: 5px;
}
.citation-picker select {
    width: 100%;
    color: var(--star-ink);
    background: #10263d;
    padding: 8px;
    border: 1px solid var(--star-edge);
    min-height: 39px;
    font-size: 14px;
    text-overflow: ellipsis;
}
.citation-summary {
    font-weight: 600;
}
.citation-summary span {
    float: right;
    color: var(--star-muted);
    font: 13px/1.55 var(--star-mono);
}
.citation-paper,
.citation-record {
    display: flex;
    width: 100%;
    min-height: 44px;
    align-items: center;
    justify-content: space-between;
    text-align: left;
    gap: 8px;
    color: var(--star-ink);
    background: transparent;
    border: none;
    font: inherit;
}
.citation-paper {
    padding: 12px;
    border-left: 2px solid var(--tone);
    background: color-mix(in srgb, var(--tone) 8%, transparent);
}
.citation-paper small,
.citation-record strong,
.citation-record small {
    display: block;
}
.citation-paper small {
    font-size: 13px;
    margin-bottom: 3px;
    color: var(--tone);
}
h3 {
    font:
        600 15px/1.4 system-ui,
        sans-serif;
    margin: 21px 0 7px;
}
.citation-record {
    padding: 11px 5px;
    border-top: 1px solid var(--star-edge);
    border-radius: 0;
    color: var(--star-accent);
}
.citation-record strong {
    font: 600 15px/1.3 var(--star-mono);
}
.citation-record small {
    color: var(--star-muted);
    font-size: 13px;
    margin-top: 4px;
    overflow-wrap: anywhere;
}
</style>
