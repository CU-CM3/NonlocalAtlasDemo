<script setup>
import { computed, inject, onBeforeUnmount, onMounted, ref, watch } from 'vue';
import { packetKey } from '../packet-selection.js';
import { resultCaption } from '../result-numbers.js';
import { relationTypes } from '../paper-relations.js';
import { rich } from '../reading.js';
import { countLabel, lanes } from './atlas.js';
import {
    comparePath,
    distancePath,
    planetPath,
    recordHref,
    resultOrbitHref,
    resultPathHref,
    savedPath,
} from './location.js';
import { measurement } from './distances.js';
import { resultGraph, mentionStyle, recordKey } from './resultPaths.js';
import BuildingIcon from './BuildingIcon.vue';
import MapIcon from './MapIcon.vue';

const { atlas, path, stop } = defineProps( { atlas: Object, path: Object, stop: Number } );
const emit = defineEmits( [ 'visit', 'preview' ] );
const graph = computed( () => resultGraph( atlas ) );
const sites = computed( () => path.nodes.map( ( row ) => row.site ) );
const packet = inject( packetKey, null );
const remaining = computed( () => sites.value.filter( ( site ) => !packet.has( site ) ).length );
const list = ref( null );
const current = computed( () => path.nodes[ stop ] );
const separation = computed( () => {
    const { start, end } = path;
    if ( start.planet === end.planet ) return measurement( start.planet, start.site, end.site );
} );

// Turning the globe keeps the stop selector in focus. Bring the active
// row and its sources into view without moving the whole page.
function revealStop() {
    const rail = list.value?.closest( '.rail-body' );
    if ( !rail || !rail.clientHeight ) return;
    if ( !current.value ) {
        rail.scrollTop = 0;
        return;
    }
    const button = list.value.querySelector( '[aria-current="step"] .path-result' );
    const row = button.getBoundingClientRect();
    const box = rail.getBoundingClientRect();
    const space = Math.max( 0, box.height - row.height );
    const pad = Math.min( 45, space / 2 );
    if ( row.top < box.top + pad || row.bottom > box.bottom - pad ) {
        const top = space < 80 ? Math.min( 4, space / 2 ) : space / 2;
        rail.scrollTop += row.top - box.top - top;
    }
}
let observer;
onMounted( () => {
    revealStop();
    const rail = list.value.closest( '.rail-body' );
    let height = rail.clientHeight;
    observer = new ResizeObserver( () => {
        if ( rail.clientHeight !== height && current.value ) revealStop();
        height = rail.clientHeight;
    } );
    observer.observe( rail );
} );
onBeforeUnmount( () => observer?.disconnect() );
watch( current, revealStop, { flush: 'post' } );

function choose( first, last, option = 1 ) {
    emit( 'visit', resultPathHref( first.site, last?.site, option ) );
}

function startAt( id ) {
    const row = graph.value.byKey.get( id );
    if ( row === path.end ) return choose( path.end, path.start, path.option );
    const keepEnd = graph.value.reach( row ).has( path.end.key );
    choose( row, keepEnd ? path.end : null );
}

function alternative( change ) {
    const choice = ( path.option - 1 + change + path.count ) % path.count;
    choose( path.start, path.end, choice + 1 );
}

function onRecord( event, key ) {
    if ( event.pointerType === 'touch' ) return;
    if ( !current.value ) return emit( 'preview', key );
    const [ id, code ] = key.split( '/' );
    emit( 'preview', id === current.value.planet.id ? code : '' );
}

function openSaved() {
    const end = path.start.planet !== path.end.planet ? path.end.site : null;
    emit( 'visit', savedPath( path.start.site, end ) );
}

function measureEnds( event ) {
    const { from, to } = separation.value;
    // A tap can reach the edge of a partly visible button. Save a
    // position that shows the whole control on return from the ruler.
    event.currentTarget.scrollIntoView( { block: 'nearest', behavior: 'instant' } );
    event.currentTarget.focus( { preventScroll: true } );
    emit( 'visit', distancePath( path.start.planet, from, to ) );
}
</script>

<template>
    <div class="result-journey">
        <div v-if="!current" class="path-ends">
            <label>
                Start result
                <select
                    aria-label="Start result"
                    :value="path.start.key"
                    @change="startAt( $event.target.value )"
                >
                    <option v-for="row in graph.rows" :key="row.key" :value="row.key">
                        {{ row.key }} · {{ row.planet.name }} ·
                        {{ resultCaption( row.site ) }}
                    </option>
                </select>
            </label>
            <label>
                End result
                <select
                    aria-label="End result"
                    :value="path.end.key"
                    @change="choose( path.start, graph.byKey.get( $event.target.value ) )"
                >
                    <option v-for="row in path.destinations.rows" :key="row.key" :value="row.key">
                        {{ row.key }} · {{ countLabel( path.destinations.distance( row ), 'step' ) }} ·
                        {{ row.planet.name }} ·
                        {{ resultCaption( row.site ) }}
                    </option>
                </select>
            </label>
            <button
                type="button"
                class="reverse-results"
                aria-label="Reverse reading order"
                title="Reverse reading order"
                @click="choose( path.end, path.start, path.option )"
            >
                <MapIcon name="reverse" />
            </button>
        </div>
        <div v-if="!current" class="path-choice">
            <h2 aria-live="polite" aria-atomic="true">
                {{ countLabel( path.steps.length, 'step' ) }}
                <span v-if="path.count > 1">· Path {{ path.option }} of {{ path.count }}</span>
            </h2>
            <template v-if="path.count > 1">
                <button
                    type="button"
                    class="icon-button"
                    aria-label="Previous result path"
                    @click="alternative( -1 )"
                >
                    <MapIcon name="previous" />
                </button>
                <button
                    type="button"
                    class="icon-button"
                    aria-label="Next result path"
                    @click="alternative( 1 )"
                >
                    <MapIcon name="next" />
                </button>
            </template>
        </div>
        <template v-if="current">
            <div class="stop-title" role="status">
                <strong>{{ current.key }} · Stop {{ stop + 1 }} of {{ path.nodes.length }}</strong>
                <h2>{{ current.planet.name }}</h2>
            </div>
            <p class="subtle">
                The globe keeps each building in place. Select a stop to turn the globe, or select a
                result to read it.
            </p>
        </template>
        <p v-else class="subtle">
            This diagram moves buildings to show the path. Select Orbit to see their positions. Gold
            arrows show text mentions. Other lines join results in one link record.
        </p>
        <button
            v-if="separation"
            type="button"
            class="action secondary measure-ends"
            data-endpoint-distance
            @click="measureEnds"
        >
            <MapIcon name="orbit" />
            {{ separation.from.code }} to {{ separation.to.code }} on {{ path.start.planet.id }} ·
            {{ separation.pair.angle.toFixed( 1 ) }}°
            <MapIcon name="next" />
        </button>
        <details class="path-method">
            <summary>How the Atlas finds this path</summary>
            <p>
                {{ graph.rows.length }} of {{ countLabel( atlas.sites.length, 'result' ) }} have a
                text mention or a link to another result. The end list shows only results that you
                can reach from the start.
            </p>
            <p>
                Each path uses the fewest steps. Two records between the same buildings count as one
                step. You can read the steps in either direction.
            </p>
            <p>
                A passage can explain why a result does not apply. The path cannot establish a proof
                or transfer a check.
            </p>
        </details>
        <ol ref="list" class="path-stops" aria-label="Results in reading order">
            <li
                v-for="( row, i ) in path.nodes"
                :key="row.key"
                :aria-current="stop === i ? 'step' : undefined"
            >
                <div class="stop-buttons">
                    <button
                        type="button"
                        class="path-result"
                        :data-result-stop="row.key"
                        :style="{ '--signal': row.site.signal.color }"
                        @click="emit( 'visit', planetPath( row.planet, row.site ) )"
                        @pointerenter="onRecord( $event, row.key )"
                        @pointerleave="emit( 'preview', '' )"
                        @focus="onRecord( $event, row.key )"
                        @blur="emit( 'preview', '' )"
                    >
                        <span class="path-plot">
                            <BuildingIcon
                                :section="row.site.section"
                                :design="row.site.building.design"
                                :theorem="row.site.building.shape === 'tower'"
                            />
                            {{ row.key }}
                        </span>
                        <span>
                            <span class="paper-number">{{ resultCaption( row.site ) }}</span>
                            <b v-html="rich( row.site.claim.title )"></b>
                            <small>
                                {{ row.site.signal.symbol }} {{ row.site.statusLabel }} · v{{
                                    row.site.claim.version
                                }}
                            </small>
                        </span>
                        <MapIcon name="next" />
                    </button>
                    <button
                        v-if="current"
                        type="button"
                        class="go-stop"
                        :aria-label="'Show stop ' + ( i + 1 ) + ' · ' + row.key + ' in orbit'"
                        :title="'Show ' + row.key + ' in orbit'"
                        :data-result-position="row.key"
                        @click="emit( 'visit', resultOrbitHref( path, i ) )"
                    >
                        <MapIcon name="focus" />
                        {{ i + 1 }}
                    </button>
                </div>
                <div v-if="path.steps[ i ]" class="path-evidence">
                    <button
                        v-for="( record, j ) in path.steps[ i ].records"
                        :key="recordKey( i, j )"
                        type="button"
                        :data-path-record="recordKey( i, j )"
                        :style="{
                            '--record': record.mention
                                ? mentionStyle.color
                                : lanes[ record.link.type ].color,
                        }"
                        @click="emit( 'visit', recordHref( record ) )"
                        @pointerenter="onRecord( $event, recordKey( i, j ) )"
                        @pointerleave="emit( 'preview', '' )"
                        @focus="onRecord( $event, recordKey( i, j ) )"
                        @blur="emit( 'preview', '' )"
                    >
                        <svg
                            viewBox="0 0 27 12"
                            width="27"
                            height="12"
                            fill="none"
                            stroke="currentColor"
                            stroke-width="1.8"
                            aria-hidden="true"
                        >
                            <path
                                d="M1 6h24"
                                :stroke-dasharray="
                                    record.mention ? null : lanes[ record.link.type ].dash
                                "
                            />
                            <path v-if="record.mention" d="m19 1 6 5-6 5" />
                        </svg>
                        <template v-if="record.mention">
                            {{ record.mention.from.code }} mentions {{ record.mention.to.code }}
                        </template>
                        <template v-else>{{ relationTypes[ record.link.type ].label }}</template>
                        <MapIcon name="next" />
                    </button>
                </div>
            </li>
        </ol>
        <div class="path-actions">
            <button
                v-if="path.start.planet !== path.end.planet"
                type="button"
                class="action secondary"
                data-compare-ends
                @click="
                    emit(
                        'visit',
                        comparePath( path.start.planet.id, path.end.planet.id, [
                            path.start.site,
                            path.end.site,
                        ] ),
                    )
                "
            >
                <MapIcon name="compare" />
                Compare {{ path.start.key }} and {{ path.end.key }}
            </button>
            <template v-if="packet">
                <button
                    type="button"
                    class="action secondary"
                    data-save-path
                    @click="remaining ? packet.add( sites ) : openSaved()"
                >
                    <MapIcon name="saved" />
                    <template v-if="remaining">
                        Save {{ countLabel( remaining, 'result' ) }} to packet
                    </template>
                    <template v-else>Map saved results</template>
                </button>
                <p v-if="!remaining" role="status" class="subtle">
                    All {{ countLabel( sites.length, 'result' ) }} are in your packet.
                    <template v-if="packet.temporary.value">
                        Export the packet before you leave this page.
                    </template>
                </p>
            </template>
        </div>
    </div>
</template>

<style scoped>
.path-ends {
    display: grid;
    grid-template-columns: minmax(0, 1fr) auto;
    align-items: center;
    gap: 8px 10px;
}
.path-ends label {
    font-size: 12px;
    color: var(--star-muted);
}
.path-ends select {
    width: 100%;
    min-height: 37px;
    display: block;
    margin-top: 4px;
    padding: 6px 7px;
    color: var(--star-ink);
    border: 1px solid var(--star-edge);
    border-radius: 5px;
    background: #10263d;
    text-overflow: ellipsis;
    cursor: pointer;
    font-size: 13px;
}
.reverse-results {
    grid-column: 2;
    grid-row: 1 / 3;
    width: 36px;
    height: 42px;
    display: grid;
    place-items: center;
    color: var(--star-accent);
    background: #10263d;
    border: 1px solid var(--star-edge);
    border-radius: 6px;
    margin-top: 16px;
}
.reverse-results:hover {
    border-color: var(--star-accent);
}
.reverse-results .map-icon {
    transform: rotate(90deg);
}
.path-choice {
    display: flex;
    align-items: center;
    margin-top: 16px;
    column-gap: 5px;
}
.result-journey .path-choice h2 {
    font-size: 19px;
    margin: 0 auto 0 0;
}
.path-choice h2 span {
    font:
        13px system-ui,
        sans-serif;
    color: var(--star-accent);
    white-space: nowrap;
}
.path-method {
    font-size: 13px;
}
.stop-title strong {
    font: 600 13px var(--star-mono);
    color: var(--star-accent);
}
.result-journey .measure-ends {
    width: 100%;
    margin-bottom: 10px;
    padding-inline: 5px;
    font-size: 13px;
}
.stop-buttons {
    display: flex;
    gap: 6px;
}
.go-stop {
    flex: none;
    display: grid;
    justify-items: center;
    align-content: center;
    gap: 5px;
    width: 36px;
    font: 600 13px var(--star-mono);
    color: var(--star-accent);
    background: #0b2034;
    border: 1px solid var(--star-edge);
    border-radius: 5px;
}
[aria-current] .go-stop {
    background: #97dfff;
    border-color: #c6eaff;
    color: #061728;
}
.go-stop:hover,
[aria-current] .path-result {
    border-color: var(--star-accent);
}
@container galaxy-rail (width < 280px) {
    .result-journey .path-result {
        gap: 5px;
        grid-template-columns: minmax(0, 1fr);
    }
    .path-result .path-plot {
        display: flex;
        align-items: center;
        gap: 6px;
    }
    .path-result .path-plot svg {
        width: 28px;
        height: 26px;
        margin: 0;
    }
    .path-result > .map-icon {
        display: none;
    }
    .result-journey .path-evidence {
        margin-left: 12px;
    }
    .result-journey .measure-ends .map-icon:first-child {
        display: none;
    }
}
.path-stops {
    list-style: none;
    padding: 0;
    margin: 17px 0;
}
.path-result {
    width: 100%;
    min-width: 0;
    text-align: left;
    display: grid;
    grid-template-columns: auto minmax(0, 1fr) auto;
    align-items: center;
    gap: 9px;
    background: linear-gradient(90deg, color-mix(in srgb, var(--signal) 9%, #091829), #0a1625);
    border: 1px solid color-mix(in srgb, var(--signal) 34%, transparent);
    padding: 9px 6px;
    border-radius: 6px;
    font-size: 13px;
}
.path-result b {
    font-weight: 560;
}
.paper-number {
    display: block;
    color: var(--star-muted);
    font-size: 12px;
    margin-bottom: 2px;
}
.path-result small {
    display: block;
    font-size: 12px;
    margin-top: 4px;
    color: var(--signal);
}
.path-plot {
    display: grid;
    text-align: center;
    justify-items: center;
    font: 600 12px var(--star-mono);
    color: var(--signal);
    min-width: 50px;
}
.path-plot svg {
    width: 42px;
    height: 38px;
    display: block;
    margin-bottom: 3px;
}
.path-result:hover,
.path-result:focus-visible {
    border-color: var(--signal);
}
.path-evidence button:hover,
.path-evidence button:focus-visible {
    background: var(--star-hover);
}
.path-evidence {
    border-left: 1px dashed #93defc85;
    margin-left: 31px;
    padding: 3px 0;
}
.path-evidence button {
    width: 100%;
    display: flex;
    align-items: center;
    border: 0;
    text-align: left;
    background: transparent;
    color: var(--record);
    font-size: 12px;
    padding: 5px 6px;
    gap: 8px;
    min-height: 34px;
}
.path-evidence svg {
    flex: none;
}
.path-evidence .map-icon {
    margin-left: auto;
}
.path-actions {
    display: grid;
    row-gap: 8px;
}
@media (max-width: 730px), (max-height: 570px) {
    .path-ends select {
        min-height: 34px;
        font-size: 14px;
    }
    .path-choice {
        margin-top: 8px;
    }
}
</style>
