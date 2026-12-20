<script setup>
import { relationDirection, relationTypes, importanceText } from '../paper-relations.js';
import { lanes } from './atlas.js';
import { routePath } from './location.js';
import MapIcon from './MapIcon.vue';

const { atlas, focusId } = defineProps( {
    atlas: Object,
    links: Array,
    focusId: String,
    site: Object,
    pair: Array,
    joint: Array,
    compact: Boolean,
} );
const emit = defineEmits( [ 'visit', 'preview' ] );
function peer( link ) {
    return atlas.planets.get( link.from === focusId ? link.to : link.from );
}
</script>

<template>
    <ul class="routes" :class="{ compact }">
        <li v-for="link in links" :key="link.id">
            <button
                type="button"
                :data-travel="link.id"
                @click="emit( 'visit', routePath( link, joint?.includes( link ) ? pair : [ site ] ) )"
                @pointerenter="$event.pointerType !== 'touch' && emit( 'preview', 'r-' + link.id )"
                @pointerleave="emit( 'preview', '' )"
                @focus="emit( 'preview', 'r-' + link.id )"
                @blur="emit( 'preview', '' )"
            >
                <span :style="{ color: lanes[ link.type ].color }">
                    <svg
                        width="23"
                        height="10"
                        viewBox="0 0 23 10"
                        fill="none"
                        stroke="currentColor"
                        stroke-width="1.7"
                        aria-hidden="true"
                    >
                        <path d="M.5 5h21" :stroke-dasharray="lanes[ link.type ].dash" />
                        <path v-if="relationTypes[ link.type ].directed" d="m16 1 6 4-6 4" />
                    </svg>
                    {{
                        focusId ? relationDirection( link, focusId ) : relationTypes[ link.type ].label
                    }}
                </span>
                <small :title="importanceText( link )">
                    {{ link.from }} {{ relationTypes[ link.type ].directed ? '→' : '·' }}
                    {{ link.to }}
                </small>
                <strong v-if="focusId && !compact">
                    {{ peer( link ).name }} · {{ peer( link ).paper.year }}
                </strong>
                <strong v-else-if="!compact">
                    {{ atlas.planets.get( link.from ).name }}
                    {{ relationTypes[ link.type ].directed ? '→' : 'and' }}
                    {{ atlas.planets.get( link.to ).name }}
                </strong>
                <MapIcon name="next" />
            </button>
        </li>
    </ul>
    <p v-if="!links.length" class="subtle">No links match the current filters.</p>
</template>

<style scoped>
.routes {
    list-style: none;
    padding: 0;
    margin: 0;
}
.routes li {
    border-bottom: 1px solid var(--star-edge);
}
.routes.compact li {
    border-bottom: none;
}
.compact.routes button {
    padding-block: 6px;
    min-height: 33px;
}
.compact.routes .map-icon {
    grid-row: 1;
}
.routes button {
    width: 100%;
    background: none;
    display: grid;
    align-items: center;
    grid-template-columns: 1fr auto 16px;
    gap: 4px 7px;
    text-align: left;
    border: none;
    color: inherit;
    padding: 12px 4px;
    font-size: 14px;
}
.routes button:hover {
    background: var(--star-hover);
}
.routes span {
    display: flex;
    align-items: center;
    gap: 6px;
    font-size: 12px;
}
.routes small {
    color: var(--star-muted);
    font: 12px var(--star-mono);
}
.routes strong {
    grid-column: span 2;
    font-weight: 500;
}
.routes .map-icon {
    grid-area: 1 / 3 / 3;
    width: 16px;
    color: var(--star-muted);
}
</style>
