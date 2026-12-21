<script setup>
import { computed, ref, watch } from 'vue';
import { relationTypes } from '../paper-relations.js';
import { rich } from '../reading.js';
import { matrixHref } from '../search-location.js';
import { countLabel, lanes, sections } from './atlas.js';
import { comparePath, linkedPath, planetPath, resultPathHref, routePath } from './location.js';
import MapIcon from './MapIcon.vue';

const { network, origin, target } = defineProps( {
    network: Object,
    origin: Object,
    target: Object,
} );
const emit = defineEmits( [ 'visit', 'preview', 'open' ] );
const matrix = computed( () => matrixHref( origin.site, { linkedOnly: true } ) );
const pair = computed( () => [ origin.site, target.site ] );
const index = computed( () => network.rows.indexOf( origin ) );
const picker = ref( null );

function step( delta ) {
    const count = network.rows.length;
    emit( 'visit', linkedPath( network.rows[ ( index.value + delta + count ) % count ] ) );
}

// Keep the picker mounted for repeated keyboard input. On a short screen,
// bring the selected building's details into view below its choice buttons.
watch(
    () => [ origin, target ],
    ( [ next ], [ previous ] ) => {
        const panel = picker.value?.closest( '.rail-body' );
        if ( !panel ) return;
        if ( next !== previous ) {
            if (
                panel.contains( document.activeElement ) &&
                !picker.value.contains( document.activeElement )
            )
                picker.value.querySelector( 'select' ).focus( { preventScroll: true } );
            panel.scrollTop = 0;
            return;
        }
        const box = panel.getBoundingClientRect();
        const choices = panel.querySelector( '.target-buttons' );
        const result = choices.nextElementSibling.getBoundingClientRect();
        let top = choices.getBoundingClientRect().top;
        // A short, single-row panel has space for a code or the result.
        // Keep a focused choice in view. A tap on the map opens the title.
        if ( result.top + 30 > top + box.height && !choices.contains( document.activeElement ) )
            top = result.top;
        if ( top < box.top || result.bottom > box.bottom ) panel.scrollTop += top - box.top - 3;
    },
    { flush: 'post' },
);
</script>

<template>
    <div class="result-network">
        <div class="origin-picker" ref="picker">
            <button
                type="button"
                class="icon-button"
                aria-label="Previous result in links"
                @click="step( -1 )"
            >
                <MapIcon name="previous" />
            </button>
            <select
                :value="index"
                aria-label="Starting result"
                @change="emit( 'visit', linkedPath( network.rows[ $event.target.selectedIndex ] ) )"
            >
                <option v-for="( row, i ) in network.rows" :key="row.key" :value="i">
                    {{ row.planet.id }} · {{ row.site.code }} · {{ row.planet.name }}
                </option>
            </select>
            <button
                type="button"
                class="icon-button"
                aria-label="Next result in links"
                @click="step( 1 )"
            >
                <MapIcon name="next" />
            </button>
        </div>
        <p class="subtle">
            This diagram shows pairs from the same link record. Select a building to see its
            position on the globe. The lines do not establish proof dependencies.
        </p>
        <template v-for="row in [ origin, target ]" :key="row.key">
            <button
                type="button"
                class="listed-result"
                :data-listed="row.key"
                :style="{ '--signal': row.site.signal.color }"
                @click="emit( 'visit', planetPath( row.planet, row.site ) )"
            >
                <span>
                    <small>
                        {{ row.planet.id }} {{ row.site.code }} ·
                        {{ row.site.building.label || sections[ row.site.section ] }} · v{{
                            row.site.claim.version
                        }}
                    </small>
                    <strong v-html="rich( row.site.claim.title )"></strong>
                    <small>{{ row.site.signal.symbol }} {{ row.site.statusLabel }}</small>
                </span>
                <MapIcon name="next" />
            </button>
            <template v-if="row === origin">
                <p class="result-count" role="status">
                    {{ countLabel( origin.targets.length, 'other result' ) }} ·
                    {{ countLabel( origin.groups.length, 'paper' ) }} ·
                    {{ countLabel( origin.links.length, 'link' ) }}
                </p>
                <div class="target-buttons" role="group" aria-label="Results in the same records">
                    <button
                        v-for="item in origin.targets"
                        :key="item.key"
                        type="button"
                        :aria-pressed="target === item"
                        :data-other-result="item.key"
                        :style="{ '--tint': item.site.signal.color }"
                        :title="item.site.textTitle + ' · ' + item.site.statusLabel"
                        @pointerenter="$event.pointerType !== 'touch' && emit( 'preview', item.key )"
                        @pointerleave="emit( 'preview', '' )"
                        @focus="emit( 'preview', item.key )"
                        @blur="emit( 'preview', '' )"
                        @click="emit( 'visit', linkedPath( origin, item ) )"
                    >
                        {{ item.site.signal.symbol }} {{ item.planet.id }} {{ item.site.code }}
                    </button>
                </div>
            </template>
        </template>
        <div class="result-actions">
            <button
                class="action compare-linked"
                type="button"
                @click="emit( 'visit', comparePath( origin.planet.id, target.planet.id, pair ) )"
            >
                <MapIcon name="compare" />
                Compare results
            </button>
            <button
                type="button"
                class="action secondary recenter"
                @click="emit( 'visit', linkedPath( target, origin ) )"
            >
                <MapIcon name="focus" />
                Start at {{ target.planet.id }} {{ target.site.code }}
            </button>
        </div>
        <h2 class="source-heading" aria-live="polite">
            Links that list {{ origin.planet.id }} {{ origin.site.code }} and
            {{ target.planet.id }} {{ target.site.code }}
        </h2>
        <button
            v-for="link in target.links"
            :key="link.id"
            type="button"
            class="result-source"
            :data-travel="link.id"
            :style="{ '--lane': lanes[ link.type ].color }"
            @pointerenter="
                $event.pointerType !== 'touch' && emit( 'preview', 'r-' + link.id + '/' + target.key )
            "
            @pointerleave="emit( 'preview', '' )"
            @focus="emit( 'preview', 'r-' + link.id + '/' + target.key )"
            @blur="emit( 'preview', '' )"
            @click="emit( 'visit', routePath( link, pair ) )"
        >
            <span>
                <strong>
                    <svg aria-hidden="true" width="26" height="12">
                        <path
                            d="M1 6H25"
                            stroke="currentColor"
                            stroke-width="2"
                            stroke-linecap="round"
                            :stroke-dasharray="lanes[ link.type ].dash"
                        />
                    </svg>
                    {{ relationTypes[ link.type ].label }}
                </strong>
                {{ link.label }}
            </span>
            <MapIcon name="next" />
        </button>
        <button
            type="button"
            class="action secondary"
            data-result-path
            @click="emit( 'visit', resultPathHref( origin.site ) )"
        >
            <MapIcon name="path" />
            Find a path from {{ origin.key }}
            <MapIcon name="next" />
        </button>
        <a
            class="action secondary"
            :href="matrix"
            @click.left.exact.prevent="emit( 'open', matrix, $event.currentTarget )"
        >
            <MapIcon name="compare" />
            {{ origin.planet.id }} {{ origin.site.code }} in the result matrix
            <MapIcon name="open" />
        </a>
        <p class="subtle">
            The selector includes {{ countLabel( network.rows.length, 'result' ) }} from
            {{ countLabel( network.records.length, 'link' ) }} that name results from both papers. AI
            assessments are provisional.
        </p>
    </div>
</template>

<style scoped>
.result-network .source-heading {
    margin: 0 0 7px;
    font:
        650 14px/1.4 system-ui,
        sans-serif;
    letter-spacing: normal;
}
.origin-picker {
    display: grid;
    grid-template-columns: auto minmax(0, 1fr) auto;
    align-items: center;
    gap: 5px;
}
.origin-picker select {
    width: 100%;
    color: var(--star-ink);
    background: #10263d;
    padding: 8px;
    border: 1px solid var(--star-edge);
    min-height: 39px;
    font-size: 14px;
    text-overflow: ellipsis;
}
.listed-result,
.result-source {
    display: flex;
    align-items: center;
    justify-content: space-between;
    text-align: left;
    gap: 8px;
    width: 100%;
    background: transparent;
    color: var(--star-ink);
    padding: 10px 5px;
    line-height: 1.4;
    border: 0;
}
.listed-result {
    padding-inline: 12px 8px;
    border-left: 2px solid var(--signal);
    background-color: color-mix(in srgb, var(--signal) 7%, transparent);
}
.listed-result small {
    display: block;
    color: var(--signal);
    font: 600 12px/1.35 var(--star-mono);
}
.listed-result strong {
    display: block;
    margin: 5px 0;
    font-size: 15px;
    text-wrap: pretty;
}
.result-network .result-count {
    margin: 17px 0 6px;
    font-size: 13px;
    color: var(--star-muted);
}
.target-buttons,
.result-actions {
    display: flex;
    gap: 6px;
    flex-wrap: wrap;
    margin-bottom: 10px;
}
.target-buttons button {
    min-height: 35px;
    font: 600 13px/1.15 var(--star-mono);
    color: var(--tint);
    background: transparent;
    border: 1px solid var(--star-edge);
    padding: 6px 8px;
}
.target-buttons [aria-pressed='true'] {
    border-color: var(--tint);
    background: color-mix(in srgb, var(--tint) 12%, transparent);
}
.result-actions {
    margin: 10px 0 20px;
}
.result-actions button {
    flex: 1 1 auto;
    padding: 9px 7px;
    min-height: 40px;
}
.result-source {
    border-top: 1px solid var(--star-edge);
    border-radius: 0;
    font-size: 13px;
}
.result-source strong {
    color: var(--lane);
    display: flex;
    align-items: center;
    gap: 7px;
    margin-bottom: 5px;
}
</style>
