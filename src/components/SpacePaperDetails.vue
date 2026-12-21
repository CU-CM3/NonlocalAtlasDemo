<script setup>
import { computed, ref, watch } from 'vue';
import SpacePaperSummary from './SpacePaperSummary.vue';
import { paperGroupName } from '../paper-groups.js';
import { relationDirection, relationTypes } from '../paper-relations.js';
import { linkHref, paperHref } from '../router/index.js';

const { paper, papers, connections, nearby, matchCount, tone, previousPaper } = defineProps( {
    paper: { type: Object, required: true },
    papers: { type: Map, required: true },
    connections: { type: Array, required: true },
    nearby: { type: Array, required: true },
    matchCount: Number,
    tone: String,
    previousPaper: Object,
} );
const emit = defineEmits( [
    'open-paper',
    'open-connection',
    'show-in-2d',
    'frame',
    'select-nearby',
    'follow',
    'back',
    'close',
] );
const panel = ref( null );
const openLink = ref( null );
const followButtons = ref( [] );
const pointedLink = ref( null );
const focusedLink = ref( null );
const pinnedLink = ref( null );
const rows = computed( () =>
    connections.map( ( link ) => ( {
        link,
        neighbor: papers.get( link.from === paper.id ? link.to : link.from ),
    } ) ),
);
const tracedRow = computed( () => {
    const id = pointedLink.value ?? focusedLink.value ?? pinnedLink.value;
    return rows.value.find( ( row ) => row.link.id === id );
} );

watch( rows, ( visible ) => {
    for ( const state of [ pointedLink, focusedLink, pinnedLink ] ) {
        if ( state.value && !visible.some( ( row ) => row.link.id === state.value ) ) state.value = null;
    }
} );

function focusRow( id ) {
    pointedLink.value = null;
    focusedLink.value = id;
}

function setTrace( id ) {
    // The button can still have focus and hover when the user clears its trace.
    focusRow( null );
    pinnedLink.value = id;
}

function focus( linkId ) {
    const button = linkId && followButtons.value.find( ( node ) => node.dataset.followLink === linkId );
    if ( button ) button.closest( 'details' ).open = true;
    else panel.value.scrollTop = 0;
    const target = button || openLink.value;
    target.focus( { preventScroll: true } );
    const bounds = target.getBoundingClientRect();
    const top = panel.value.querySelector( 'header' ).getBoundingClientRect().bottom + 6;
    const bottom = panel.value.getBoundingClientRect().bottom - 6;
    if ( bounds.bottom > bottom ) panel.value.scrollTop += bounds.bottom - bottom;
    else if ( bounds.top < top ) panel.value.scrollTop += bounds.top - top;
}
defineExpose( { focus, tracedRow, pinnedLink } );
</script>

<template>
    <aside
        ref="panel"
        id="space-paper-details"
        class="dot-preview space-paper-details"
        :data-tone="tone"
        aria-labelledby="space-paper-title"
        @keydown.esc.stop.prevent="emit( 'close' )"
    >
        <header>
            <button
                v-if="previousPaper"
                class="back"
                type="button"
                :aria-label="'Back to ' + previousPaper.title"
                :title="'Back to ' + previousPaper.title"
                @click="emit( 'back' )"
            >
                ← Back
            </button>
            <p>
                {{ paper.id }} · {{ paper.year }} · {{ paperGroupName( paper ) }}
                <template v-if="matchCount !== undefined">
                    · {{ matchCount }}
                    {{ matchCount === 1 ? 'matching result' : 'matching results' }}
                </template>
            </p>
            <button
                type="button"
                class="frame-paper"
                aria-label="Focus on paper"
                title="Center and zoom in on this paper (F)"
                @click="emit( 'frame' )"
            >
                <svg
                    width="18"
                    height="18"
                    viewBox="0 0 24 24"
                    fill="none"
                    stroke="currentColor"
                    stroke-width="1.8"
                    aria-hidden="true"
                >
                    <path d="M3 9V4h5m8 0h5v5m0 6v5h-5M8 20H3v-5" />
                    <circle cx="12" cy="12" r="3.5" />
                </svg>
            </button>
            <button type="button" aria-label="Close paper details" @click="emit( 'close' )">
                Close
            </button>
        </header>
        <h2 id="space-paper-title">{{ paper.title }}</h2>
        <SpacePaperSummary :paper="paper" />
        <div class="paper-actions">
            <a
                ref="openLink"
                class="open-paper"
                aria-describedby="space-paper-title"
                :href="paperHref( paper.id )"
                @click.left.exact.prevent="
                    emit( 'open-paper', paper.id, undefined, $event.currentTarget )
                "
            >
                Open paper
            </a>
            <button
                type="button"
                class="show-in-2d"
                aria-describedby="space-paper-title"
                @click="emit( 'show-in-2d', paper.id )"
            >
                Show in 2D
            </button>
            <select
                v-if="nearby.length"
                class="nearby-papers"
                aria-label="Inspect nearby papers"
                title="Inspect another paper near this point"
                @change="emit( 'select-nearby', $event.target.value )"
            >
                <option value="" disabled selected>Nearby ({{ nearby.length }})</option>
                <option v-for="other in nearby" :key="other.id" :value="other.id">
                    {{ other.year }} · {{ other.shortTitle }}
                </option>
            </select>
        </div>
        <details
            v-if="connections.length"
            :key="paper.id"
            :open="!!previousPaper"
            @toggle="!$event.currentTarget.open && setTrace( null )"
        >
            <summary>Connection evidence ({{ connections.length }})</summary>
            <ul>
                <li
                    v-for="{ link, neighbor } in rows"
                    :key="link.id"
                    :class="{ traced: tracedRow?.link.id === link.id }"
                    :style="{ '--link-color': relationTypes[ link.type ].color }"
                    @pointerenter="$event.pointerType !== 'touch' && ( pointedLink = link.id )"
                    @pointerleave="pointedLink = null"
                    @focusin="focusRow( link.id )"
                    @focusout="focusedLink = null"
                >
                    <a
                        :href="linkHref( link.id )"
                        @click.left.exact.prevent="
                            emit( 'open-connection', link, $event.currentTarget )
                        "
                    >
                        <small>
                            {{ relationDirection( link, paper.id ) }} · {{ neighbor.id }} ·
                            {{ neighbor.year }}
                        </small>
                        {{ neighbor.title }}
                    </a>
                    <span class="connection-actions">
                        <button
                            ref="followButtons"
                            type="button"
                            class="follow"
                            :data-follow-link="link.id"
                            :aria-label="'Show on map, ' + neighbor.title"
                            @click="emit( 'follow', neighbor.id, link.id )"
                        >
                            Show on map
                        </button>
                        <button
                            type="button"
                            class="trace"
                            :data-trace-link="link.id"
                            :aria-pressed="pinnedLink === link.id"
                            :aria-label="
                                ( pinnedLink === link.id ? 'Clear trace' : 'Trace' ) +
                                ', ' +
                                relationTypes[ link.type ].label +
                                ', ' +
                                neighbor.title
                            "
                            @click="setTrace( pinnedLink === link.id ? null : link.id )"
                        >
                            {{ pinnedLink === link.id ? 'Clear trace' : 'Trace' }}
                        </button>
                    </span>
                </li>
            </ul>
        </details>
        <p v-else class="empty-links">No visible connections.</p>
    </aside>
</template>

<style scoped>
.space-paper-details {
    max-height: min(58%, calc(100% - 145px));
    overscroll-behavior: contain;
}
.space-paper-details h2 {
    text-wrap: balance;
}
header {
    position: sticky;
    top: -14px;
    z-index: 1;
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 12px;
    margin: -4px 0 3px;
    background: white;
}
header p {
    flex: 1;
    margin: 0;
}
.space-paper-details .frame-paper {
    display: grid;
    place-items: center;
    width: 38px;
    padding: 0;
    color: var(--green);
}
header button,
.connection-actions button {
    white-space: nowrap;
}
.connection-actions {
    display: grid;
    gap: 5px;
    padding-block: 6px;
}
.space-paper-details .trace {
    color: var(--green);
    padding-inline: 8px;
}
.space-paper-details .trace[aria-pressed='true'] {
    color: white;
    background: var(--green);
    border-color: var(--green);
}
.space-paper-details .back,
.space-paper-details .show-in-2d,
.space-paper-details .follow {
    color: var(--green);
    background: var(--area-wash);
    padding-inline: 8px;
}
.space-paper-details .paper-actions {
    align-items: center;
    flex-wrap: wrap;
    gap: 6px 12px;
    margin: 6px 0;
}
.nearby-papers {
    width: 108px;
    min-height: 44px;
    padding: 8px 6px;
    font-size: 14px;
    color: var(--green);
    background-color: white;
    border: 1px solid var(--line);
    border-radius: 5px;
    cursor: pointer;
}
.open-paper,
summary,
li a {
    padding: 9px 0;
    font-size: 14px;
}
.open-paper {
    display: inline-flex;
    align-items: center;
    min-height: 44px;
    font-weight: 600;
}
details,
.empty-links {
    border-top: 1px solid var(--line);
}
summary {
    cursor: pointer;
    color: var(--atlas-ink);
    font-weight: 600;
}
ul {
    list-style: none;
    padding: 0;
    margin: 0;
}
li + li {
    border-top: 1px solid var(--line);
}
li {
    display: grid;
    grid-template-columns: minmax(0, 1fr) auto;
    align-items: center;
    gap: 10px;
}
li.traced {
    background: color-mix(in srgb, var(--link-color) 8%, white);
    box-shadow: -5px 0 var(--link-color);
}
li.traced small {
    color: var(--atlas-ink);
    font-weight: 600;
}
li a {
    display: block;
    line-height: 1.45;
    overflow-wrap: anywhere;
}
small {
    display: block;
    color: var(--atlas-muted);
}
.empty-links {
    padding-top: 8px;
}
@media (max-width: 600px) {
    .space-paper-details {
        top: auto;
        bottom: calc(70px + env(safe-area-inset-bottom));
        max-height: min(45%, calc(100% - 180px));
    }
    .space-paper-details h2 {
        font-size: 16px;
    }
}
@media (max-width: 365px) {
    .space-paper-details {
        padding-inline: 9px;
    }
    .space-paper-details .paper-actions {
        gap: 6px;
    }
    .paper-actions .open-paper,
    .paper-actions .show-in-2d,
    .nearby-papers {
        font-size: 13px;
    }
    .paper-actions .show-in-2d {
        padding-inline: 6px;
    }
    .nearby-papers {
        width: 104px;
    }
}
</style>
