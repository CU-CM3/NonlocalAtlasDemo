<script setup>
import { computed } from 'vue';
import { countLabel } from './atlas.js';
import MapIcon from './MapIcon.vue';

const { atlas, selection } = defineProps( { atlas: Object, selection: Object } );
const emit = defineEmits( [ 'pin' ] );
const planets = computed( () =>
    [ ...atlas.planets.values() ].sort( ( a, b ) => a.id.localeCompare( b.id, 'en', { numeric: true } ) ),
);
const origin = computed( () => selection?.origin );
const other = computed( () => selection?.other );
const groups = computed( () => {
    if ( !origin.value ) return [];
    const linked = [];
    const hidden = [];
    const remaining = [];
    for ( const planet of planets.value ) {
        if ( planet === origin.value ) continue;
        if ( selection.byId.has( planet.id ) ) linked.push( planet );
        else if ( selection.connected.has( planet.id ) ) hidden.push( planet );
        else remaining.push( planet );
    }
    return [
        { label: 'Linked papers', papers: linked },
        { label: 'Links hidden by filters', papers: hidden },
        { label: 'No direct link', papers: remaining },
    ].filter( ( group ) => group.papers.length );
} );
function choose( id ) {
    emit( 'pin', id ? [ origin.value.id, id ] : [ origin.value.id ] );
}
</script>

<template>
    <div class="pin-controls" role="group" aria-label="Pin paper links">
        <select
            aria-label="Pin links for a paper"
            :value="origin?.id || ''"
            :style="{ '--area': origin?.color }"
            @change="emit( 'pin', $event.target.value ? [ $event.target.value ] : null )"
        >
            <option value="">All papers</option>
            <option v-for="p in planets" :key="p.id" :value="p.id">
                {{ p.id }} · {{ p.name }}
            </option>
        </select>
        <button v-if="selection" type="button" data-unpin @click="emit( 'pin', null )">
            <MapIcon name="close" />
            {{ origin ? 'Clear' : 'Cancel' }}
        </button>
        <button
            v-else
            type="button"
            data-pick-paper
            title="Select a planet to pin its links"
            @click="emit( 'pin', [] )"
        >
            <MapIcon name="focus" />
            Pick on map
        </button>
        <template v-if="origin && planets.length > 1">
            <select
                aria-label="Second paper"
                :value="other?.id || ''"
                :style="{ '--area': other?.color }"
                @change="choose( $event.target.value )"
            >
                <option value="">
                    {{
                        selection.byId.size
                            ? countLabel( selection.byId.size, 'linked paper' )
                            : 'Choose a second paper'
                    }}
                </option>
                <optgroup v-for="group in groups" :key="group.label" :label="group.label">
                    <option v-for="p in group.papers" :key="p.id" :value="p.id">
                        {{ p.id }} · {{ p.name }}
                    </option>
                </optgroup>
            </select>
            <button
                v-if="other"
                type="button"
                data-swap
                aria-label="Swap papers"
                title="Swap papers"
                @click="emit( 'pin', [ other.id, origin.id ] )"
            >
                <MapIcon name="reverse" />
                Swap
            </button>
        </template>
    </div>
    <p v-if="selection && !origin" role="status" class="subtle">
        Select a planet to keep its links on the map.
    </p>
</template>

<style scoped>
.pin-controls {
    display: grid;
    grid-template-columns: minmax(0, 1fr) auto;
    gap: 6px;
    margin: 4px 0 8px;
}
select,
button {
    min-height: 36px;
    font-size: 13px;
    border-radius: 5px;
    border: 1px solid var(--star-edge);
}
select {
    min-width: 0;
    padding: 4px 6px;
    background: #0e2336;
    color: var(--star-ink);
    border-left: 3px solid var(--area, var(--star-muted));
    text-overflow: ellipsis;
}
button {
    display: flex;
    align-items: center;
    justify-content: center;
    gap: 5px;
    padding: 4px 8px;
    background: transparent;
    color: var(--star-accent);
}
@container galaxy-rail (width < 275px) {
    .pin-controls {
        grid-template-columns: minmax(0, 1fr);
    }
}
</style>
