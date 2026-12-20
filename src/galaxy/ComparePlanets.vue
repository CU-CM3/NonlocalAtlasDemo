<script setup>
import { computed, inject, ref } from 'vue';
import { comparisonHref } from '../router/index.js';
import { countLabel } from './atlas.js';
import { citationPath, comparePath, resultChoice } from './location.js';
import { requestedAddress } from './travel.js';
import CompareWorld from './CompareWorld.vue';
import MapIcon from './MapIcon.vue';

const { atlas, view, routes, records } = defineProps( {
    atlas: Object,
    view: Object,
    routes: Object,
    records: Array,
} );
const emit = defineEmits( [ 'visit', 'open', 'pick', 'links', 'common', 'path' ] );
const pair = ref( null );
const actions = ref( null );
const changePapers = ref( null );
const worlds = ref( [] );
const selected = computed( () => view.ends.map( ( end ) => end.current ) );
const link = computed( () => selected.value.every( Boolean ) && comparisonHref( ...selected.value ) );
const joint = computed( () => records.filter( ( record ) => record.selected ).length );
const requested = inject( requestedAddress, () => '' );
function choose( side, item ) {
    emit( 'visit', resultChoice( atlas, requested(), view.ends, side, item ) );
}
function swap() {
    emit( 'visit', comparePath( view.to, view.from, [ ...selected.value ].reverse() ) );
}
function open( href, trigger ) {
    emit( 'open', href, trigger );
}
function controls() {
    return [
        ...pair.value.querySelectorAll( '.world-name' ),
        ...actions.value.querySelectorAll( 'button' ),
    ];
}
function remember() {
    return {
        comparison: worlds.value.map( ( world ) => world.remember() ),
        control: controls().indexOf( document.activeElement ),
    };
}
function focus( position ) {
    let target = pair.value;
    if ( position?.comparison ) {
        for ( const world of worlds.value ) world.restore( position.comparison );
        target = controls()[ position.control ] || target;
    }
    target?.focus( { preventScroll: true } );
}
defineExpose( {
    focus,
    remember,
    revisit: () => worlds.value.forEach( ( world ) => world.reset() ),
} );
</script>

<template>
    <div
        ref="pair"
        class="compare-planets"
        role="region"
        tabindex="-1"
        :aria-label="'Compare ' + view.from + ' and ' + view.to"
    >
        <button type="button" class="key-jump" @click="changePapers.focus( { preventScroll: true } )">
            Skip to comparison controls
        </button>
        <CompareWorld
            v-for="( end, i ) in view.ends"
            :key="end.planet.id"
            ref="worlds"
            :end="end"
            :partner="selected[ 1 - i ]"
            :atlas="atlas"
            :routes="routes"
            @visit="emit( 'visit', $event )"
            @choose="choose( i, $event )"
            @open="open"
        />
    </div>
    <footer ref="actions" class="pair-actions">
        <div class="pair-actions-left">
            <button
                ref="changePapers"
                type="button"
                class="change-pair"
                aria-label="Change papers"
                aria-haspopup="dialog"
                @click="emit( 'pick' )"
            >
                <MapIcon name="compare" />
                <span>Change papers</span>
                <span class="short" aria-hidden="true">Papers</span>
            </button>
            <button
                type="button"
                class="icon-button"
                aria-label="Swap papers"
                title="Swap papers"
                @click="swap"
            >
                <MapIcon name="reverse" />
            </button>
            <button
                v-if="records.length"
                type="button"
                class="pair-links"
                aria-haspopup="dialog"
                @click="emit( 'links' )"
            >
                <MapIcon name="routes" />
                {{ countLabel( records.length, 'link' ) }}
            </button>
            <button
                v-else
                class="pair-links"
                type="button"
                aria-haspopup="dialog"
                @click="emit( 'path' )"
            >
                <MapIcon name="path" />
                Find path
            </button>
            <button
                class="shared-citations"
                type="button"
                aria-label="Shared citations"
                title="Find common references and papers that cite both papers"
                @click="emit( 'visit', citationPath( view.from, view.to ) )"
            >
                <MapIcon name="citations" />
                <span>Shared citations</span>
                <span class="short" aria-hidden="true">Citations</span>
            </button>
            <button
                class="pair-common"
                type="button"
                aria-label="What the papers have in common"
                aria-haspopup="dialog"
                title="Compare research areas, author names, citations and topics"
                @click="emit( 'common' )"
            >
                <MapIcon name="common" />
                <span>In common</span>
                <span class="short" aria-hidden="true">Common</span>
            </button>
        </div>
        <div class="pair-info">
            <span role="status" :data-joint="joint > 0">
                <template v-if="!records.length">No direct link in the Atlas</template>
                <template v-else-if="link">
                    {{
                        joint > 1
                            ? joint + ' links list both results'
                            : joint
                              ? 'One link lists both results'
                              : 'No link lists both results'
                    }}
                </template>
                <template v-else>Select a result on each planet</template>
            </span>
            <a
                v-if="link"
                class="action"
                aria-label="Compare results"
                :href="link"
                @click.left.exact.prevent="open( link, $event.currentTarget )"
            >
                <span>
                    Compare
                    <span class="full-action">results</span>
                </span>
                <MapIcon name="open" />
            </a>
            <span v-else-if="!records.length" class="instruction">
                Select a result on each planet
            </span>
        </div>
    </footer>
</template>

<style scoped>
.compare-planets {
    grid-area: map;
    position: relative;
    display: grid;
    grid-template-columns: repeat(2, minmax(0, 1fr));
    grid-template-rows: minmax(0, 1fr);
    min-height: 0;
    min-width: 0;
}
.compare-planets:focus {
    outline: none;
}
.pair-actions,
.pair-actions-left,
.pair-info,
.pair-actions button {
    display: flex;
    align-items: center;
    gap: 10px;
}
.pair-actions {
    grid-area: controls;
    justify-content: space-between;
    padding: 11px max(var(--side-space), env(safe-area-inset-right))
        max(11px, env(safe-area-inset-bottom)) max(var(--side-space), env(safe-area-inset-left));
    background: #05101eeb;
    border-top: 1px solid var(--star-edge);
    font-size: 14px;
}
.pair-actions button:not(.icon-button) {
    padding: 6px 12px;
    gap: 8px;
    min-height: 38px;
    color: var(--star-accent);
    background: transparent;
    border: 1px solid var(--star-edge);
    font-size: 14px;
}
.pair-info {
    min-height: 42px;
    color: var(--star-muted);
}
.pair-info [data-joint='true'] {
    color: var(--star-accent);
}
.pair-info .action {
    white-space: nowrap;
}
.pair-actions-left .short {
    display: none;
}
@media (max-width: 1060px) {
    .pair-actions-left .short {
        display: inline;
    }
    .pair-actions-left button span:not(.short),
    .shared-citations .map-icon,
    .pair-common .map-icon {
        display: none;
    }
}
@media (max-width: 820px) {
    .pair-info,
    .pair-actions,
    .pair-actions-left {
        gap: 5px;
        font-size: 13px;
    }
    .pair-actions button:not(.icon-button),
    .pair-info .action {
        font-size: 13px;
        padding: 6px 8px;
        gap: 5px;
    }
}
@media (max-width: 650px) and (min-height: 491px) {
    .pair-actions {
        flex-direction: column;
        align-items: stretch;
        padding-block: 5px max(5px, env(safe-area-inset-bottom));
    }
    .pair-actions-left,
    .pair-info {
        justify-content: space-between;
    }
    .pair-info {
        min-height: 38px;
        gap: 12px;
    }
    .pair-info .action,
    .pair-actions button:not(.icon-button) {
        min-height: 36px;
        padding: 6px 7px;
    }
    .pair-info .instruction {
        text-align: right;
    }
}
@media (max-height: 490px) {
    .pair-actions {
        padding-block: 3px;
    }
    .pair-info {
        font-size: 12px;
        min-height: 34px;
    }
    .change-pair .map-icon,
    .pair-links .map-icon,
    .pair-info .map-icon {
        display: none;
    }
    .pair-actions button:not(.icon-button),
    .pair-info .action {
        padding: 4px;
        min-height: 33px;
        font-size: 12px;
    }
}
@media (max-width: 440px) {
    .pair-links .map-icon {
        display: none;
    }
}
@media (max-width: 383px),
    (min-width: 651px) and (max-width: 750px),
    (max-width: 635px) and (max-height: 490px) {
    .change-pair .short,
    .pair-links .map-icon {
        display: none;
    }
    .pair-actions-left .change-pair .map-icon {
        display: block;
    }
    .pair-actions-left {
        gap: 3px;
    }
    .pair-actions-left button:not(.icon-button) {
        padding-inline: 5px;
    }
}
@media (max-width: 549px) and (max-height: 490px) {
    .pair-actions {
        padding-inline: max(6px, env(safe-area-inset-left)) max(6px, env(safe-area-inset-right));
    }
    .pair-info .instruction,
    .pair-actions-left .short {
        display: none;
    }
    .pair-actions-left .map-icon {
        display: block;
    }
    .pair-actions-left .pair-links .map-icon {
        display: none;
    }
    .pair-actions-left {
        flex: none;
        white-space: nowrap;
    }
    .pair-info {
        line-height: 1.2;
    }
    /* Keep link evidence available to screen readers in a short window. */
    .pair-info:has(.action) [role='status'] {
        position: absolute;
        width: 1px;
        height: 1px;
        overflow: hidden;
        clip-path: inset(50%);
    }
}
@media (max-width: 389px) and (max-height: 490px) {
    .pair-info .full-action {
        display: none;
    }
}
</style>
