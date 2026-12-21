<script setup>
import { computed, ref } from 'vue';
import { paperText, relationDirection } from '../paper-relations.js';
import { countLabel, lanes, types } from './atlas.js';
import { pinPath, planetPath, routePath } from './location.js';
import BuildingIcon from './BuildingIcon.vue';
import LinkFilters from './LinkFilters.vue';
import MapIcon from './MapIcon.vue';
import PaperAlternatives from './PaperAlternatives.vue';

const { selection, atlas, enabled, peer, drawn } = defineProps( {
    selection: Object,
    atlas: Object,
    enabled: Set,
    peer: String,
    drawn: Number,
    fitted: Boolean,
} );
const emit = defineEmits( [ 'pin', 'visit', 'preview', 'fit-pair', 'toggle' ] );
const origin = computed( () => selection.origin );
const other = computed( () => selection.other );
const filterButton = ref( null );
function reveal() {
    filterButton.value?.focus( { preventScroll: true } );
    const filters = new Set( [ ...enabled, ...selection.hiddenTypes ] );
    emit( 'visit', pinPath( selection.ids, filters ) );
}
const rows = computed( () =>
    [ ...selection.byId.values() ].sort( ( a, b ) => b.links.length - a.links.length ),
);
const resultCounts = computed(
    () => new Map( selection.records.map( ( { link, results } ) => [ link.id, results.length ] ) ),
);
const hasReview = computed(
    () =>
        other.value &&
        selection.records.some( ( row ) =>
            row.results.some( ( { site } ) =>
                site.assessments.some( ( review ) => review.method === 'ai_review' ),
            ),
        ),
);
function show( key, event ) {
    if ( event?.pointerType !== 'touch' ) emit( 'preview', key );
}
function inspect( link, event ) {
    const item = event.target.closest( '[data-source-result], [data-locator-result]' )?.dataset;
    show( item?.sourceResult || item?.locatorResult || 'r-' + link.id, event );
}
function resultLabel( site ) {
    const label = site.building.label;
    if ( label && label !== 'Contribution' ) return label;
    return site.section === 'numerical' ? 'Numerical work' : 'Theoretical result';
}
</script>

<template>
    <div class="pinned-links">
        <div class="pin-toolbar">
            <div class="totals" role="status">
                <span>
                    <span class="sr-only">
                        {{ origin.id }}
                        <template v-if="other">and {{ other.id }}</template>
                    </span>
                    {{ countLabel( selection.links.length, 'link' ) }}
                    <template v-if="!other">· {{ countLabel( rows.length, 'paper' ) }}</template>
                </span>
                <button v-if="selection.hidden" type="button" class="reveal" @click="reveal">
                    Show {{ selection.hidden }} hidden
                    {{ selection.hidden === 1 ? 'link' : 'links' }}
                </button>
                <span v-if="drawn != null && drawn < selection.links.length">
                    {{ countLabel( drawn, 'line' ) }} shown
                </span>
            </div>
            <button v-if="other" type="button" data-fit-pair @click="emit( 'fit-pair' )">
                <MapIcon :name="fitted ? 'back' : 'focus'" />
                {{ fitted ? 'Zoom back' : 'Fit pair' }}
            </button>
            <details>
                <summary ref="filterButton">
                    Filters
                    <template v-if="enabled.size !== types.length">
                        · {{ enabled.size }}/{{ types.length }}
                    </template>
                </summary>
                <LinkFilters
                    rail
                    label="Filter pinned links"
                    :enabled="enabled"
                    @toggle="emit( 'toggle', $event )"
                />
            </details>
        </div>
        <p v-if="!selection.links.length" class="subtle">
            <template v-if="selection.hidden">The filters hide all matching links.</template>
            <template v-else-if="other">
                The Atlas records no direct link between these papers.
            </template>
            <template v-else>
                The Atlas records no direct links for this paper in this view.
            </template>
        </p>
        <template v-else-if="!other">
            <p class="subtle">Select a planet or a paper below to see the sources.</p>
            <button
                v-for="{ planet, links } in rows"
                :key="planet.id"
                type="button"
                class="linked-paper"
                :class="{ lit: peer === planet.id }"
                :data-linked-paper="planet.id"
                @click="emit( 'pin', [ origin.id, planet.id ] )"
                @pointerenter="show( 'p-' + planet.id, $event )"
                @pointerleave="show( '' )"
                @focus="show( 'p-' + planet.id )"
                @blur="show( '' )"
            >
                <b :style="{ color: planet.color }">{{ planet.id }}</b>
                <strong>{{ planet.name }}</strong>
                <small>{{ planet.paper.year }}</small>
                <MapIcon name="next" />
                <span class="link-kinds">
                    <span
                        v-for="link in links"
                        :key="link.id"
                        :style="{ color: lanes[ link.type ].color }"
                    >
                        {{ relationDirection( link, origin.id ) }}
                        <template v-if="resultCounts.get( link.id )">
                            · {{ countLabel( resultCounts.get( link.id ), 'result' ) }}
                        </template>
                    </span>
                </span>
            </button>
        </template>
        <template v-else>
            <p v-if="hasReview" class="subtle">AI assessments of results are provisional.</p>
            <section
                v-for="{ link, results, type, locators, unresolved } in selection.records"
                :key="link.id"
                class="record"
                :class="{ lit: peer === link.id }"
                :data-pair-link="link.id"
                :style="{ '--lane': lanes[ link.type ].color }"
                @pointerover="inspect( link, $event )"
                @pointerleave="show( '' )"
                @focusin="inspect( link, $event )"
                @focusout="show( '' )"
            >
                <button
                    class="record-title"
                    type="button"
                    :data-travel="link.id"
                    @click="emit( 'visit', routePath( link ) )"
                >
                    <span>{{ type.label }}</span>
                    <b>{{ link.from }} {{ type.directed ? '→' : '—' }} {{ link.to }}</b>
                    <MapIcon name="next" />
                    <strong v-if="link.type !== 'citation'">
                        {{ paperText( link.label, atlas.items ) }}
                    </strong>
                </button>
                <div class="basis">
                    {{
                        link.basis === 'source_explicit'
                            ? 'Stated in the source'
                            : 'Atlas comparison'
                    }}
                    <span v-if="unresolved">· Unresolved reference check</span>
                </div>
                <div v-if="results.length" class="results">
                    <button
                        v-for="{ planet, site, key } in results"
                        :key="key"
                        type="button"
                        :class="{ named: peer === key }"
                        :data-source-result="key"
                        :title="resultLabel( site ) + ' · ' + site.textTitle"
                        :style="{ '--signal': site.signal.color }"
                        @click="emit( 'visit', planetPath( planet, site ) )"
                    >
                        <BuildingIcon :design="site.building.design" :section="site.section" />
                        <b>{{ planet.id }} {{ site.code }}</b>
                        <small class="result-name">{{ resultLabel( site ) }}</small>
                        <span class="sr-only">{{ site.textTitle }}</span>
                        <small>{{ site.signal.symbol }} {{ site.statusLabel }}</small>
                    </button>
                </div>
                <div
                    v-if="locators.length === 1"
                    class="locator"
                    :data-locator-result="locators[ 0 ].key"
                >
                    <b>{{ locators[ 0 ].label }}</b>
                    <strong v-if="locators[ 0 ].title">{{ locators[ 0 ].title }}</strong>
                    {{ locators[ 0 ].locator }}
                </div>
                <details v-else-if="locators.length">
                    <summary>{{ countLabel( locators.length, 'source location' ) }}</summary>
                    <div
                        v-for="( row, i ) in locators"
                        :key="i"
                        class="locator"
                        :data-locator-result="row.key"
                        :class="{ named: row.key && peer === row.key }"
                    >
                        <strong>
                            <b>{{ row.label }}</b>
                            {{ row.title }}
                        </strong>
                        {{ row.locator }}
                    </div>
                </details>
            </section>
        </template>
        <PaperAlternatives
            v-if="other && !selection.links.length && !selection.hidden"
            :atlas="atlas"
            :from="origin.id"
            :to="other.id"
            :filters="enabled"
            include-current
            @visit="emit( 'visit', $event )"
        />
        <div class="visit-papers">
            <button
                v-for="id in selection.ids"
                :key="id"
                class="action secondary"
                type="button"
                @click="emit( 'visit', planetPath( atlas.planets.get( id ) ) )"
            >
                <MapIcon name="orbit" />
                Open {{ id }}
            </button>
        </div>
    </div>
</template>

<style scoped>
.pin-toolbar,
.link-kinds,
.visit-papers {
    display: flex;
    align-items: baseline;
    flex-wrap: wrap;
    gap: 3px 9px;
}
.pin-toolbar {
    align-items: center;
    min-height: 34px;
    margin-bottom: 6px;
}
.pin-toolbar details[open] {
    width: 100%;
}
.pin-toolbar details[open] :deep(.rail-filters) {
    margin: 4px 0 8px;
}
.pin-toolbar button {
    display: flex;
    align-items: center;
    gap: 4px;
    padding: 6px 3px;
    color: var(--star-accent);
    font-size: 13px;
}
.pin-toolbar summary {
    font-size: 13px;
    padding-block: 6px;
}
.pin-toolbar .reveal {
    font-size: 12px;
    padding: 3px 0;
    min-height: 24px;
}
.totals {
    flex: 1;
    font-size: 13px;
    color: var(--star-muted);
}
.totals > span {
    display: block;
}
.totals > span:first-child {
    color: var(--star-ink);
    font-weight: 600;
}
p {
    margin: 6px 0 10px;
}
button {
    background: transparent;
    border: 0;
    text-align: left;
    color: inherit;
}
b,
.linked-paper small {
    font: 600 12px var(--star-mono);
}
strong {
    font-weight: 550;
}
.linked-paper,
.record-title {
    display: grid;
    align-items: center;
    gap: 3px 7px;
    width: 100%;
    padding: 10px 4px;
}
.linked-paper {
    grid-template-columns: 3ch minmax(0, 1fr) auto 16px;
    border-top: 1px solid var(--star-edge);
}
.linked-paper.lit,
.record:is(.lit, :hover, :focus-within) {
    background: var(--star-hover);
}
.linked-paper small,
.linked-paper .map-icon {
    color: var(--star-muted);
}
.link-kinds {
    grid-column: 2 / -1;
    font-size: 12px;
}
.record {
    border-left: 2px solid var(--lane);
    padding: 0 8px 8px 11px;
    background: #071625bd;
    margin-top: 12px;
}
.record-title {
    grid-template-columns: minmax(0, 1fr) auto 18px;
    font-size: 13px;
    padding: 8px 0 4px;
    color: var(--lane);
}
.record-title strong {
    grid-column: 1 / -1;
    font-size: 14px;
    line-height: 1.4;
    color: var(--star-ink);
}
.basis,
.locator,
summary {
    color: var(--star-muted);
    font-size: 12px;
}
.basis span {
    color: #ffcb82;
}
.results {
    display: grid;
    grid-template-columns: repeat(auto-fit, minmax(min(132px, 100%), 1fr));
    gap: 5px;
    margin: 7px 0;
}
.results button {
    display: grid;
    grid-template-columns: 30px minmax(0, 1fr);
    align-items: center;
    padding: 5px;
    border-radius: 4px;
    background: #11263c;
    color: var(--signal);
}
.results b {
    color: var(--star-ink);
}
.results .named {
    box-shadow: inset 0 0 0 1px var(--signal);
}
.results svg {
    grid-row: 1 / 4;
    width: 27px;
    height: 26px;
}
.results small {
    font-size: 12px;
    line-height: 1.3;
}
.results .result-name {
    margin: 2px 0;
    color: #cbdcea;
}
summary {
    color: var(--star-accent);
    cursor: pointer;
    padding: 4px 0;
}
.locator {
    margin-top: 7px;
}
.locator strong {
    display: block;
    color: var(--star-ink);
}
.locator.named {
    background: var(--star-hover);
    box-shadow: -4px 0 var(--lane);
}
.locator b {
    color: var(--lane);
}
.visit-papers {
    margin-top: 14px;
}
.visit-papers button {
    flex: 1;
    white-space: nowrap;
}
</style>
