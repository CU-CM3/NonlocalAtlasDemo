<script setup>
import { computed, nextTick, ref } from 'vue';
import { countLabel } from './atlas.js';
import DesignOptions from './DesignOptions.vue';

const { highlight, site, total } = defineProps( {
    highlight: Object,
    site: Object,
    total: Number,
} );
const emit = defineEmits( [ 'change', 'inspect' ] );
const first = computed( () => highlight.results[ 0 ] );
const label = ref( null );
const showTypes = computed( () => highlight.options.length > 1 || !!highlight.designs.length );
const showStatus = computed( () => highlight.sectors.length > 1 || !!highlight.status );
function select( section, status = '' ) {
    emit( 'change', { section, status, basis: highlight.basis, matchesOnly: highlight.matchesOnly } );
}
function clear() {
    // The message and its button disappear when the reader clears the filter.
    const panel = label.value.closest( '.rail-body' );
    emit( 'change', {} );
    nextTick( () => {
        const control = panel?.querySelector(
            '.types select, .types button, .building-heading button, [data-building]',
        );
        control?.focus( { preventScroll: true } );
    } );
}
</script>

<template>
    <div
        v-if="!site && ( showTypes || showStatus )"
        role="group"
        aria-label="Highlight buildings"
        class="types"
    >
        <select
            v-if="showTypes"
            aria-label="Building type"
            :value="highlight.section"
            @change="select( $event.target.value )"
        >
            <option v-for="item in highlight.options" :key="item.key" :value="item.key">
                {{ item.name }} · {{ item.count }}
            </option>
            <DesignOptions :types="highlight.designs" />
        </select>
        <span v-else>Highlight</span>
        <template v-if="showStatus">
            <button
                v-for="sector in highlight.sectors"
                type="button"
                :key="sector.key"
                :data-signal="sector.key"
                :aria-pressed="highlight.status === sector.key"
                :title="sector.label + ' · ' + countLabel( sector.n, 'result' )"
                :aria-label="'Highlight ' + sector.label + ' · ' + countLabel( sector.n, 'result' )"
                :style="{ '--signal': sector.signal.color }"
                @click="
                    select( highlight.section, highlight.status === sector.key ? '' : sector.key )
                "
            >
                <b aria-hidden="true">{{ sector.signal.symbol }}</b>
                {{ sector.n }}
            </button>
        </template>
    </div>
    <div v-if="highlight.active" ref="label" class="filter-summary">
        <span role="status">
            {{ highlight.label }} ·
            <template v-if="site">
                {{ highlight.results.indexOf( site ) + 1 }} of {{ highlight.count }}
            </template>
            <template v-else-if="highlight.count">
                {{ highlight.count }} of {{ total }} highlighted
            </template>
            <template v-else>No matching buildings</template>
        </span>
        <button
            v-if="!site && first"
            type="button"
            class="first-highlight"
            :aria-label="'Inspect ' + first.code + ' · ' + first.textTitle"
            @click="emit( 'inspect', first )"
        >
            Inspect {{ first.code }}
        </button>
        <button type="button" aria-label="Clear building highlights" @click="clear">Clear</button>
    </div>
</template>

<style scoped>
.types,
.filter-summary {
    display: flex;
    align-items: center;
    gap: 6px;
    font-size: 13px;
    margin-top: 12px;
}
.types {
    flex-wrap: wrap;
}
.types select,
.types span {
    flex: 1 1 120px;
    min-width: 0;
}
.types select,
.types button {
    padding: 5px 8px;
    color: var(--star-ink);
    background: #0b1b2e;
    min-height: 34px;
    border: 1px solid var(--star-edge);
    border-radius: 5px;
}
.types button {
    display: inline-flex;
    align-items: center;
    justify-content: center;
    gap: 5px;
    min-width: 42px;
    font: 600 13px var(--star-mono);
    color: var(--signal);
    border-color: color-mix(in srgb, var(--signal) 46%, transparent);
}
.types b {
    font-size: 15px;
}
.types button:hover,
.types button[aria-pressed='true'] {
    border-color: var(--signal);
}
.types button[aria-pressed='true'] {
    color: #041420;
    background: var(--signal);
}
.filter-summary {
    justify-content: space-between;
    background: #0d2237;
    padding: 4px 8px;
    border-left: 2px solid var(--star-accent);
    color: var(--star-ink);
    line-height: 1.5;
}
.filter-summary button {
    color: var(--star-accent);
    padding: 6px 8px;
    font-weight: 600;
    background: transparent;
    border: 1px solid var(--star-edge);
    border-radius: 4px;
    white-space: nowrap;
}
.filter-summary .first-highlight {
    margin-left: auto;
    color: var(--star-ink);
    background: #183652;
}
.filter-summary button:hover {
    background: var(--star-hover);
    border-color: var(--star-accent);
}
</style>
