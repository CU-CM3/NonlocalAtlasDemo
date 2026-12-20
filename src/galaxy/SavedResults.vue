<script setup>
import { computed, inject, ref, watch } from 'vue';
import { packetKey } from '../packet-selection.js';
import { rich } from '../reading.js';
import { countLabel } from './atlas.js';
import { comparePath, linkedPath, planetPath, savedPath } from './location.js';
import MapIcon from './MapIcon.vue';
import PaperAlternatives from './PaperAlternatives.vue';
import RouteList from './RouteList.vue';

const { view, atlas, peer } = defineProps( { view: Object, atlas: Object, peer: String } );
const emit = defineEmits( [ 'visit', 'preview' ] );
const packet = inject( packetKey, null );
const saved = computed( () => view.collection );
const origin = computed( () => saved.value.origin );
const target = computed( () => saved.value.target );
const panel = ref( null );
const pickers = computed( () => {
    const { origin, target, items, choices } = saved.value;
    return [
        { name: 'Center', selected: origin, options: items },
        { name: 'Compare with', selected: target, options: choices },
    ].filter( ( picker ) => picker.selected );
} );

function select( side, result ) {
    const current = origin.value;
    if ( side === 0 ) {
        // If the new center was the comparison planet, keep the other result.
        const other = target.value?.planet === result.planet ? current : target.value;
        emit( 'visit', savedPath( result.site, other?.site ) );
    } else emit( 'visit', savedPath( current.site, result.site ) );
}
function compare() {
    const { origin, target } = saved.value;
    emit( 'visit', comparePath( origin.planet.id, target.planet.id, [ origin.site, target.site ] ) );
}
function open( entry ) {
    emit( 'visit', planetPath( entry.planet, entry.site ) );
}

// An outer planet can change the selection while the reader is looking at
// the bottom of a long list. Keep keyboard focus on a map target or picker.
watch(
    () => target.value?.key,
    ( current, last ) => {
        if ( !current || !last || document.querySelector( 'dialog[open]' ) ) return;
        const active = document.activeElement;
        if ( active?.closest( '.saved-choice, .saved-actions' ) ) return;
        const choice = panel.value?.querySelector( '.saved-choice + .saved-choice' );
        if ( active?.closest( '.saved-peer' ) )
            choice?.querySelector( 'select' )?.focus( { preventScroll: true } );
        choice?.scrollIntoView( { block: 'nearest' } );
    },
    { flush: 'post' },
);
</script>

<template>
    <div class="saved-results" ref="panel">
        <div class="saved-heading">
            <h2>Saved results</h2>
            <button
                v-if="packet"
                class="saved-packet"
                type="button"
                aria-haspopup="dialog"
                @click="packet.show( $event.currentTarget )"
            >
                Research packet
                <MapIcon name="open" />
            </button>
        </div>
        <p role="status" class="subtle">
            {{ countLabel( saved.items.length, 'result' ) }} on
            {{ countLabel( saved.byId.size, 'paper' ) }} in this map.
            <template v-if="saved.outside">
                Outside this map · {{ countLabel( saved.outside, 'result' ) }}.
            </template>
        </p>
        <p v-if="saved.missing" class="subtle">
            A requested result is no longer in this packet. The map shows the available selection.
        </p>
        <p v-if="packet?.temporary.value" class="subtle">
            This browser could not store the selection. Export the packet before leaving the page.
        </p>
        <template v-if="origin">
            <div
                v-for="( picker, i ) in pickers"
                :key="picker.name"
                class="saved-choice"
                :data-saved-choice="picker.selected.key"
                :style="{ '--signal': picker.selected.site.signal.color }"
            >
                <label>
                    {{ picker.name }}
                    <select
                        :value="picker.selected.key"
                        :aria-label="i ? 'Compare with a saved result' : 'Center on a saved result'"
                        @change="select( i, picker.options[ $event.target.selectedIndex ] )"
                    >
                        <option v-for="entry in picker.options" :key="entry.key" :value="entry.key">
                            {{ entry.planet.id }} {{ entry.site.code }} ·
                            {{ entry.site.building.label ? entry.site.building.label + ' · ' : '' }}
                            {{ entry.planet.name }}
                        </option>
                    </select>
                </label>
                <button
                    class="saved-open"
                    type="button"
                    @pointerenter="
                        $event.pointerType !== 'touch' &&
                        emit( 'preview', 'p-' + picker.selected.planet.id )
                    "
                    @pointerleave="emit( 'preview', '' )"
                    @focus="emit( 'preview', 'p-' + picker.selected.planet.id )"
                    @blur="emit( 'preview', '' )"
                    @click="open( picker.selected )"
                >
                    <span>
                        <small>
                            {{ picker.selected.site.signal.symbol }}
                            {{ picker.selected.site.statusLabel }} · v{{
                                picker.selected.site.claim.version
                            }}
                        </small>
                        <strong v-html="rich( picker.selected.site.claim.title )"></strong>
                    </span>
                    <MapIcon name="next" />
                </button>
            </div>

            <template v-if="target">
                <p class="sr-only" role="status">
                    {{ origin.key }} and {{ target.key }}.
                    {{ countLabel( saved.links.length, 'paper link' ) }}.
                    {{ countLabel( saved.joint.length, 'record' ) }} with both results.
                </p>
                <div class="saved-actions">
                    <button class="action" type="button" @click="compare">
                        <MapIcon name="compare" />
                        Compare results
                    </button>
                    <button
                        class="action secondary saved-swap"
                        type="button"
                        aria-label="Swap saved results"
                        @click="emit( 'visit', savedPath( target.site, origin.site ) )"
                    >
                        <MapIcon name="reverse" />
                        Swap
                    </button>
                </div>
                <button
                    v-if="saved.joint.length"
                    class="action secondary result-links"
                    type="button"
                    @click="emit( 'visit', linkedPath( origin, target ) )"
                >
                    <MapIcon name="citations" />
                    {{
                        saved.joint.length === 1
                            ? '1 link lists'
                            : saved.joint.length + ' links list'
                    }}
                    both results
                    <MapIcon name="next" />
                </button>
                <p v-else-if="saved.links.length" class="subtle">
                    No link in this map names both selected results.
                </p>
                <template v-if="saved.links.length">
                    <h4>Paper links · {{ origin.planet.id }} and {{ target.planet.id }}</h4>
                    <RouteList
                        :atlas="atlas"
                        :focus-id="origin.planet.id"
                        :links="saved.links"
                        :pair="[ origin.site, target.site ]"
                        :joint="saved.joint"
                        compact
                        @visit="emit( 'visit', $event )"
                        @preview="emit( 'preview', $event )"
                    />
                </template>
                <template v-else>
                    <p>
                        No direct link connects {{ origin.planet.id }} and {{ target.planet.id }} in
                        this map.
                    </p>
                    <PaperAlternatives
                        :atlas="atlas"
                        :from="origin.planet.id"
                        :to="target.planet.id"
                        @visit="emit( 'visit', $event )"
                    />
                </template>
            </template>
            <p v-else class="subtle">Save a result on another planet to compare the two results.</p>

            <p class="subtle">
                Each ring counts saved results by check status. Lines show all direct links to the
                center paper. A paper link alone cannot establish a proof dependency.
            </p>
            <template v-if="view.neighbors.rows.length">
                <h4>Other saved papers</h4>
                <div v-for="{ system, rows } in view.neighbors.groups" :key="system.name">
                    <h3 :style="{ color: system.color }">{{ system.name }}</h3>
                    <button
                        v-for="row in rows"
                        :key="row.planet.id"
                        type="button"
                        class="saved-peer"
                        :data-saved-planet="row.planet.id"
                        :aria-pressed="row.planet === target.planet"
                        :class="{ near: peer === row.planet.id }"
                        @pointerenter="
                            $event.pointerType !== 'touch' && emit( 'preview', 'p-' + row.planet.id )
                        "
                        @pointerleave="emit( 'preview', '' )"
                        @focus="emit( 'preview', 'p-' + row.planet.id )"
                        @blur="emit( 'preview', '' )"
                        @click="select( 1, row.planet === target.planet ? target : row.current )"
                    >
                        <span>{{ row.planet.id }} · {{ row.planet.name }}</span>
                        <small>
                            {{ row.entries.length }} saved ·
                            {{ countLabel( row.links.length, 'link' ) }}
                        </small>
                    </button>
                </div>
            </template>
        </template>
        <template v-else>
            <h3>Start with a building</h3>
            <p>
                Open a planet and select a building. Select Save to packet to keep its result here.
            </p>
            <p>To load a packet from a file, select Research packet.</p>
        </template>
        <p class="subtle">
            This selection belongs to this tab. Open Research packet to import or export results.
            The address alone does not transfer your packet.
        </p>
    </div>
</template>

<style scoped>
.saved-heading,
.saved-packet,
.saved-open,
.saved-actions,
.saved-peer {
    display: flex;
    align-items: center;
    gap: 8px;
    justify-content: space-between;
}
.saved-heading {
    flex-wrap: wrap;
}
.saved-results .saved-heading h2 {
    margin: 0;
}
.saved-results button:not(.action) {
    border: none;
    background: transparent;
    text-align: left;
    padding: 6px 4px;
}
.saved-packet,
.saved-choice label,
.saved-open small {
    color: var(--star-accent);
    font-size: 13px;
}
.saved-results p {
    margin: 9px 0;
}
.saved-results h3 {
    font-size: 14px;
    margin: 14px 0 6px;
}
.saved-choice {
    padding: 8px 10px 3px;
    border-radius: 6px;
    margin: 10px 0;
    border-left: 2px solid var(--signal);
    background: #0d2132;
}
.saved-choice label {
    font-weight: 600;
}
.saved-choice select {
    display: block;
    padding: 6px;
    min-height: 37px;
    min-width: 0;
    max-width: 100%;
    width: 100%;
    margin: 5px 0 0;
    text-overflow: ellipsis;
    border: 1px solid var(--star-edge);
    border-radius: 4px;
    color: var(--star-ink);
    background: #122d44;
    font-size: 13px;
}
.saved-open,
.saved-peer {
    width: 100%;
    color: var(--star-ink);
    line-height: 1.42;
    font-size: 14px;
    overflow-wrap: anywhere;
}
.saved-open small {
    display: block;
    margin: 2px 0 4px;
    color: var(--signal);
}
.saved-open span,
.saved-peer span {
    min-width: 0;
}
.saved-actions button:first-child {
    flex: 1;
}
.saved-results .saved-peer {
    flex-wrap: wrap;
    gap: 5px;
    border-radius: 3px;
}
.saved-results .saved-peer[aria-pressed='true'],
.saved-results .saved-peer.near {
    color: var(--star-accent);
    background: #12334d;
}
.saved-peer small {
    font-size: 12px;
    color: var(--star-muted);
}
</style>
