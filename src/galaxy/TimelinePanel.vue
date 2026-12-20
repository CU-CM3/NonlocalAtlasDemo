<script setup>
import { computed } from 'vue';
import { yearPath, planetPath, topicPath } from './location.js';
import { countLabel } from './atlas.js';
import { appearsThisYear } from './timeline.js';
import { publicationFilters } from './publicationFilters.js';
import { topicFields } from './topics.js';
import MapIcon from './MapIcon.vue';
import MarkedPassage from './MarkedPassage.vue';
import RouteList from './RouteList.vue';

const { view, atlas, links, showLinks } = defineProps( {
    view: Object,
    atlas: Object,
    links: Array,
    showLinks: Boolean,
} );
const emit = defineEmits( [ 'visit', 'links', 'preview' ] );
const record = computed( () => view.timeline );
const filters = computed( () => publicationFilters( atlas ) );
const choices = computed( () => {
    const available = ( item ) =>
        [ view.system, view.second ].every( ( area ) => !area || item.firstYears.has( area.name ) );
    return [
        { label: 'Author names', items: filters.value.authors.filter( available ) },
        { label: 'Shared topics', items: filters.value.topics.filter( available ) },
    ].filter( ( group ) => group.items.length );
} );
const listing = computed( () => showLinks || !!view.second );
const changes = computed( () => links.filter( ( link ) => appearsThisYear( record.value, link ) ) );
const papers = computed( () => record.value.records.filter( ( p ) => p.paper.year === view.year ) );
const groups = computed( () => [
    {
        label: listing.value
            ? 'Links to or from a ' + view.year + ' paper'
            : 'Published in ' + view.year,
        rows: listing.value ? changes.value : papers.value,
    },
    {
        label: listing.value ? 'Links between earlier papers' : 'Earlier papers',
        rows: listing.value
            ? links.filter( ( link ) => !appearsThisYear( record.value, link ) )
            : record.value.records.slice( papers.value.length ),
    },
] );
function focusSystem( name ) {
    emit( 'visit', yearPath( view.year, view.filters, atlas.areas.get( name ), null, view.subset ) );
}
function filterBy( key ) {
    const item = filters.value.byKey.get( key );
    emit( 'visit', yearPath( view.year, view.filters, view.system, view.second, item ) );
}
function firstYear() {
    emit(
        'visit',
        yearPath( record.value.series[ 0 ].year, view.filters, view.system, view.second, view.subset ),
    );
}
</script>

<template>
    <div class="timeline-panel">
        <div class="ledger" role="status">
            <h2>{{ view.year }}</h2>
            <div>
                <strong>{{ countLabel( record.records.length, 'paper' ) }}</strong>
                <span>{{ countLabel( links.length, 'link' ) }}</span>
            </div>
        </div>
        <div v-if="view.second" class="areas">
            <button
                v-for="area in [ view.system, view.second ]"
                :key="area.name"
                :style="{ color: area.color }"
                @click="focusSystem( area.name )"
            >
                {{ area.name }}
                <MapIcon name="next" />
            </button>
        </div>
        <select
            v-else
            :value="view.system?.name || ''"
            aria-label="Research area on the timeline"
            @change="focusSystem( $event.target.value )"
        >
            <option value="">All systems</option>
            <option v-for="area in record.systems" :key="area.name" :value="area.name">
                {{ area.name }} · {{ record.counts.get( area.name ) }}
            </option>
        </select>
        <select
            v-if="choices.length"
            class="timeline-filter"
            :value="view.subset?.key || ''"
            aria-label="Filter by author name or topic"
            @change="filterBy( $event.target.value )"
        >
            <option value="">All authors and topics</option>
            <optgroup v-for="group in choices" :key="group.label" :label="group.label">
                <option v-for="item in group.items" :key="item.key" :value="item.key">
                    {{ item.kind === 'author' ? 'Author' : 'Topic' }} · {{ item.label }}
                </option>
            </optgroup>
        </select>
        <button
            v-if="!record.records.length && record.series.length"
            class="action secondary first-match"
            type="button"
            @click="firstYear"
        >
            First publication in {{ record.series[ 0 ].year }}
            <MapIcon name="next" />
        </button>
        <p class="subtle timeline-scope">
            <template v-if="view.second">
                The totals cover the papers in these two systems and the links between the systems.
            </template>
            <template v-else-if="view.system">
                The totals include papers in this system and their links to all systems through
                {{ view.year }}.
            </template>
            <template v-else>
                The map shows papers through {{ view.year }}. White arcs mark papers from
                {{ view.year }}.
            </template>
            <template v-if="view.subset?.kind === 'author'">
                Each author list contains this exact name. Two authors can have the same name.
            </template>
            <template v-if="view.subset?.kind === 'topic'">
                Each paper contains this term in its Atlas record.
            </template>
        </p>
        <div v-if="!view.second" class="mode-tabs" role="group" aria-label="Changes this year">
            <button type="button" :aria-pressed="!listing" @click="emit( 'links', false )">
                Papers
                <span>{{ papers.length }}</span>
            </button>
            <button type="button" :aria-pressed="listing" @click="emit( 'links', true )">
                Links
                <span>{{ changes.length }}</span>
            </button>
        </div>
        <template v-if="listing">
            <slot />
            <p class="subtle">
                A link appears when both papers are visible. A source can cite an earlier
                manuscript.
            </p>
        </template>
        <template v-for="( group, i ) in groups" :key="group.label">
            <h3 v-if="!i || group.rows.length">
                {{ group.label }}
                <small>{{ group.rows.length }}</small>
            </h3>
            <p v-if="!i && !group.rows.length" class="subtle">
                {{
                    listing
                        ? 'No links match this year and the selected types.'
                        : 'No paper in this selection has a publication date in ' + view.year + '.'
                }}
            </p>
            <RouteList
                v-if="listing && group.rows.length"
                :atlas="atlas"
                :links="group.rows"
                @visit="emit( 'visit', $event )"
                @preview="emit( 'preview', $event )"
            />
            <template v-if="!listing">
                <button
                    v-for="planet in group.rows"
                    :key="planet.id"
                    :data-published-paper="planet.id"
                    :data-published-year="planet.paper.year"
                    class="arrival"
                    :style="{ '--area': planet.color }"
                    @click="emit( 'visit', planetPath( planet ) )"
                    @pointerenter="
                        $event.pointerType !== 'touch' && emit( 'preview', 'p-' + planet.id )
                    "
                    @pointerleave="emit( 'preview', '' )"
                    @focus="emit( 'preview', 'p-' + planet.id )"
                    @blur="emit( 'preview', '' )"
                >
                    <b>{{ planet.id }}</b>
                    <span>
                        {{ planet.name }}
                        <small>{{ planet.paper.year }} · {{ planet.system }}</small>
                        <small v-if="view.subset" :data-match="view.subset.kind">
                            {{ topicFields[ view.subset.matches.get( planet.id ).key ] || 'Authors' }} ·
                            <MarkedPassage :quote="view.subset.matches.get( planet.id )" />
                        </small>
                    </span>
                    <MapIcon name="next" />
                </button>
            </template>
        </template>
        <button
            v-if="view.subset?.kind === 'topic'"
            class="action secondary topic-map"
            type="button"
            @click="emit( 'visit', topicPath( view.subset, view.filters ) )"
        >
            Show {{ view.subset.label }} in all years
            <MapIcon name="next" />
        </button>
    </div>
</template>

<style scoped>
.ledger,
.areas button,
h3 {
    display: flex;
    justify-content: space-between;
    align-items: center;
    gap: 8px;
}
.timeline-panel .ledger h2 {
    font: 600 clamp(32px, 3.6vw, 48px) / 1.1 var(--star-mono);
    letter-spacing: -0.055em;
    margin: 0;
}
.ledger {
    padding-bottom: 14px;
    font: 13px/1.55 var(--star-mono);
    text-align: right;
}
.ledger strong {
    display: block;
    color: var(--star-accent);
}
.timeline-filter,
.first-match,
.topic-map {
    margin-top: 7px;
}
.arrival small[data-match] {
    line-height: 1.54;
    color: #c7d8e8;
    overflow-wrap: anywhere;
}
.arrival > span {
    min-width: 0;
}
select {
    width: 100%;
    min-width: 0;
    padding: 7px;
    min-height: 38px;
    background-color: #0e2134;
    border: 1px solid var(--star-edge);
    text-overflow: ellipsis;
    color: inherit;
    font: inherit;
    font-size: 13px;
}
h3 {
    margin: 17px 0 6px;
    color: #e3effb;
    font-weight: 600;
    font-size: 14px;
}
h3 small {
    color: var(--star-muted);
    font: 12px var(--star-mono);
}
.areas button,
.arrival {
    width: 100%;
    background: none;
    border: none;
    text-align: left;
    border-bottom: 1px solid var(--star-edge);
    padding: 10px 2px;
    font:
        500 14px/1.45 system-ui,
        sans-serif;
    color: inherit;
}
.arrival {
    display: grid;
    align-items: center;
    grid-template-columns: 34px 1fr 18px;
    gap: 10px;
}
.arrival b {
    font: 600 13px var(--star-mono);
    color: var(--area);
}
.arrival small {
    display: block;
    font-size: 12px;
    margin-top: 3px;
    color: var(--star-muted);
}
.arrival .map-icon {
    color: var(--star-muted);
}
@media (max-width: 760px), (max-height: 590px) {
    .ledger {
        padding-bottom: 7px;
        font-size: 12px;
    }
    .timeline-panel .ledger h2 {
        font-size: 27px;
    }
    .timeline-scope {
        position: absolute;
        width: 1px;
        height: 1px;
        overflow: hidden;
        clip-path: inset(50%);
    }
    .timeline-panel h3 {
        margin-top: 8px;
    }
}
@media (max-width: 760px) and (orientation: portrait) {
    .ledger strong {
        display: inline;
        margin-right: 10px;
    }
}
</style>
