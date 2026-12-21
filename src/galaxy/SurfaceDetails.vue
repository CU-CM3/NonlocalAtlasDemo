<script setup>
import { computed } from 'vue';
import { rich, sourceStatus } from '../reading.js';
import { hasInteriorExperiment } from './interior.js';
import { paperHref } from '../router/index.js';
import { matrixHref } from '../search-location.js';
import { countLabel, sections, sourceSites } from './atlas.js';
import {
    linkedPath,
    mentionPath,
    resultPathHref,
    toggleBuildingPath,
    topicPath,
} from './location.js';
import { mentionsFor } from './mentions.js';
import { measureClick, measureDescription } from './measureTool.js';
import { sharedTopics } from './topics.js';
import MapIcon from './MapIcon.vue';
import BuildingIcon from './BuildingIcon.vue';
import BuildingFilter from './BuildingFilter.vue';
import RouteList from './RouteList.vue';
import ResultStatus from './ResultStatus.vue';
import ResultNotes from './ResultNotes.vue';
import SavedTools from './SavedTools.vue';

const { atlas, planet, site, tool, links, highlight, landed, farPlots, showArrows } = defineProps( {
    atlas: Object,
    planet: Object,
    site: Object,
    tool: Object,
    links: Array,
    highlight: Object,
    landed: Boolean,
    farPlots: Set,
    showArrows: Boolean,
} );
const emit = defineEmits( [
    'visit',
    'open',
    'preview',
    'highlight',
    'mark',
    'experiment',
    'locations',
    'toggle-arrows',
] );
const districts = computed( () =>
    Object.entries( sections ).map( ( [ section, title ] ) => ( {
        title: section === 'numerical' ? 'Experiments and methods' : title,
        section,
        sites: planet.sites.filter( ( row ) => row.section === section ),
    } ) ),
);
const theorems = computed(
    () => planet.sites.filter( ( row ) => row.building.shape === 'tower' ).length,
);
const indexed = computed( () =>
    site ? links.filter( ( link ) => sourceSites( planet, link ).includes( site ) ) : [],
);
const resultUrl = computed( () => site && paperHref( planet.id, site.claim.id, site.section ) );
const linked = computed( () => atlas.network.bySite.get( site ) );
const mentions = computed( () => mentionsFor( planet, site ) );
const topics = computed( () => sharedTopics( atlas ).byPlanet.get( planet.id ) );

function inspect( row ) {
    emit( 'visit', toggleBuildingPath( planet, site, row, landed ) );
}
function beyond( row ) {
    return !landed && farPlots?.has( row.code );
}
// Focusing an off-screen button scrolls the list under a stationary
// pointer. A late pointerleave from the previous tile must not erase
// the keyboard preview, and scrolling alone does not select a new tile.
let previewCode = '';
function preview( row, event ) {
    if ( event.pointerType === 'touch' || event.buttons ) return;
    previewCode = row.code;
    emit( 'preview', previewCode );
}
function release( row ) {
    if ( previewCode !== row.code ) return;
    previewCode = '';
    emit( 'preview', '' );
}
function neighbor( offset ) {
    const { results, count } = highlight;
    const index = results.indexOf( site );
    inspect( results[ ( index + offset + count ) % count ] );
}
</script>

<template>
    <BuildingFilter
        :highlight="highlight"
        :site="site"
        :total="planet.sites.length"
        @change="emit( 'highlight', $event )"
        @inspect="inspect"
    />
    <section
        v-if="site || mentions.length"
        :class="{ 'site-facts': site }"
        :style="{ '--signal': site?.signal.color }"
        :data-inspecting="site?.claim.id"
    >
        <template v-if="site">
            <div class="building-heading">
                <span>{{ site.code }} · {{ site.building.label || sections[ site.section ] }}</span>
                <button
                    v-if="highlight.count > 1"
                    type="button"
                    aria-label="Previous building"
                    class="icon-button"
                    @click="neighbor( -1 )"
                >
                    <MapIcon name="previous" />
                </button>
                <button
                    v-if="highlight.count > 1"
                    type="button"
                    aria-label="Next building"
                    class="icon-button"
                    @click="neighbor( 1 )"
                >
                    <MapIcon name="next" />
                </button>
                <button
                    type="button"
                    aria-label="Close result details"
                    title="Exit focus"
                    class="icon-button"
                    @click="inspect()"
                >
                    <MapIcon name="close" />
                </button>
            </div>
            <h3 v-html="rich( site.claim.title )"></h3>
            <p class="subtle">
                <span v-html="sourceStatus( site.claim )"></span>
                · Version {{ site.claim.version }}
                <template v-if="site.building.indexed">· In theorem index</template>
            </p>
            <ResultStatus :site="site" />
            <button
                v-if="planet.sites.length > 1"
                type="button"
                class="planet-spacing"
                data-locations
                aria-haspopup="dialog"
                @click="emit( 'locations' )"
            >
                <MapIcon name="orbit" />
                {{ landed ? 'Globe positions · ' : 'Distances from ' }}{{ site.code }}
                <MapIcon name="next" />
            </button>
            <button
                v-if="hasInteriorExperiment( site )"
                class="run-experiment"
                type="button"
                aria-haspopup="dialog"
                @click="emit( 'experiment' )"
            >
                <MapIcon name="experiment" />
                Run interior experiment
            </button>
            <ResultNotes :key="site.claim.id" :site="site" />
            <a
                class="action"
                :href="resultUrl"
                @click.left.exact.prevent="emit( 'open', resultUrl, $event.currentTarget )"
            >
                Open result and evidence
                <MapIcon name="open" />
            </a>
            <SavedTools :site="site" @visit="emit( 'visit', $event )" />
            <a
                class="action secondary"
                :href="matrixHref( site )"
                @click.left.exact.prevent="emit( 'open', matrixHref( site ), $event.currentTarget )"
            >
                <MapIcon name="compare" />
                {{ planet.id }} {{ site.code }} in the result matrix
                <MapIcon name="open" />
            </a>
            <button
                v-if="mentions.length || linked"
                class="action secondary"
                type="button"
                data-result-path
                @click="emit( 'visit', resultPathHref( site ) )"
            >
                <MapIcon name="path" />
                Find a path from {{ planet.id }}/{{ site.code }}
                <MapIcon name="next" />
            </button>
        </template>
        <div v-if="mentions.length" class="mention-tools">
            <button
                class="action secondary text-mentions"
                type="button"
                @click="emit( 'visit', mentionPath( planet, site ? mentions[ 0 ] : null, landed ) )"
            >
                <MapIcon name="book" />
                <span v-if="site && mentions.length === 1">
                    Text mention · {{ mentions[ 0 ].from.code }} → {{ mentions[ 0 ].to.code }}
                </span>
                <span v-else>
                    {{ countLabel( mentions.length, 'text mention' ) }}
                    {{ site ? 'with ' + site.code : landed ? 'within ' + planet.id : '' }}
                </span>
                <MapIcon name="next" />
            </button>
            <button
                v-if="!landed"
                class="action secondary toggle-arrows"
                type="button"
                aria-label="Arrows for text mentions"
                :title="
                    showArrows
                        ? 'Hide text mentions on the globe'
                        : 'Show text mentions on the globe'
                "
                :aria-pressed="showArrows"
                @click="emit( 'toggle-arrows' )"
            >
                <MapIcon name="arrows" />
                <span>Arrows</span>
            </button>
        </div>
        <template v-if="indexed.length">
            <h4>Links that reference this result</h4>
            <button
                v-if="linked"
                class="action secondary result-links"
                type="button"
                @click="emit( 'visit', linkedPath( linked ) )"
            >
                <MapIcon name="citations" />
                Map results in these links · {{ linked.targets.length }}
                <MapIcon name="next" />
            </button>
            <RouteList
                :atlas="atlas"
                :focus-id="planet.id"
                :links="indexed"
                :site="site"
                @visit="emit( 'visit', $event )"
            />
        </template>
    </section>
    <button
        v-if="!site && planet.sites.length > 1"
        type="button"
        aria-haspopup="dialog"
        data-locations
        class="planet-spacing"
        @click="emit( 'locations' )"
    >
        <MapIcon name="orbit" />
        <strong>{{ landed ? 'Globe positions' : 'Building locations' }}</strong>
        <span v-if="!landed && planet.sites.length > 2">
            {{ farPlots?.size || 0 }} on the far side
        </span>
        <MapIcon name="next" />
    </button>
    <section v-for="district in districts" :key="district.section" class="district">
        <h3>
            {{ district.title }}
            <span>
                <template v-if="district.section === 'theory' && theorems">
                    {{ countLabel( theorems, 'theorem' ) }} ·
                </template>
                {{ countLabel( district.sites.length, 'result' ) }}
            </span>
        </h3>
        <p class="subtle" v-if="!district.sites.length">
            The Atlas lists no results in this section.
        </p>
        <div v-else class="district-plots">
            <button
                v-for="row in district.sites"
                :key="row.claim.id"
                :data-building="row.code"
                :data-far-side="beyond( row ) || undefined"
                :data-status="row.status"
                :data-claim="row.claim.id"
                :class="{
                    matched: row.match,
                    selected: highlight.active && highlight.results.includes( row ),
                }"
                :style="{ '--signal': row.signal.color }"
                :aria-pressed="row === ( tool?.from || site )"
                :aria-keyshortcuts="tool?.readings.has( row ) ? 'Shift+Enter' : undefined"
                :aria-description="
                    row === site && !tool?.active
                        ? 'Select again to exit focus.'
                        : measureDescription( tool, row )
                "
                :data-ruler-origin="tool?.active && tool.from === row ? row.code : undefined"
                :title="
                    row.textTitle +
                    ' · ' +
                    row.statusLabel +
                    ( beyond( row ) ? ' · Far side' : '' ) +
                    ( row === site && !tool?.active ? ' · Select again to exit focus' : '' )
                "
                :aria-label="
                    row.code +
                    ' · ' +
                    ( row.building.label || district.title ) +
                    ' · ' +
                    row.textTitle +
                    ' · ' +
                    row.statusLabel +
                    ( beyond( row ) ? ' · Far side' : '' ) +
                    ( highlight.active && highlight.results.includes( row ) ? ' · Highlighted' : '' )
                "
                @pointermove="preview( row, $event )"
                @pointerleave="release( row )"
                @focus="preview( row, $event )"
                @blur="release( row )"
                @keydown.shift.enter.exact="measureClick( tool, row, $event, emit )"
                @click="measureClick( tool, row, $event, emit ) || inspect( row )"
            >
                <BuildingIcon
                    :section="row.section"
                    :theorem="row.building.shape === 'tower'"
                    :design="row.building.design"
                />
                <span>
                    <i aria-hidden="true">{{ row.signal.symbol }}</i>
                    {{ row.code }}
                </span>
            </button>
        </div>
    </section>
    <section v-if="planet.checks.total" class="signal-key">
        <h4>Result checks</h4>
        <div
            v-for="{ key, n, signal, label } in planet.checks.sectors"
            :key="key"
            :style="{ '--signal': signal.color }"
        >
            <i aria-hidden="true">{{ signal.symbol }}</i>
            <span>{{ label }}</span>
            <strong>{{ n }}</strong>
        </div>
    </section>
    <p v-if="planet.hasAiReview" class="subtle">
        AI assessments are provisional. Each check applies only to the result version it covers.
    </p>
    <details v-if="planet.paper.demoQuestion || topics?.length" class="reading-question">
        <summary>
            {{
                !planet.paper.demoQuestion
                    ? 'Shared topics'
                    : topics?.length
                      ? 'Reading question and shared topics'
                      : 'Reading question'
            }}
        </summary>
        <p v-if="planet.paper.demoQuestion" v-html="rich( planet.paper.demoQuestion )"></p>
        <template v-if="topics?.length">
            <p class="subtle">Select a term to see which paper records contain it.</p>
            <div class="terms">
                <button
                    v-for="term in topics"
                    :key="term.id"
                    type="button"
                    :data-topic="term.id"
                    @click="emit( 'visit', topicPath( term ) )"
                >
                    {{ term.label }} · {{ countLabel( term.rows.length, 'paper' ) }}
                </button>
            </div>
        </template>
    </details>
</template>

<style scoped>
.reading-question {
    margin-top: 12px;
    border-top: 1px solid var(--star-edge);
    overflow-wrap: anywhere;
}
.reading-question summary {
    cursor: pointer;
    padding: 11px 0;
}
.terms {
    display: flex;
    flex-wrap: wrap;
    gap: 7px;
}
.terms button {
    padding: 7px 10px;
    min-height: 36px;
    background: #0d2337;
    color: var(--star-ink);
    border: 1px solid var(--star-edge);
    font-size: 13px;
}
.district h3 {
    margin: 18px 0 8px;
    display: flex;
    flex-wrap: wrap;
    gap: 3px 8px;
    align-items: baseline;
    justify-content: space-between;
    font-size: 15px;
}
.planet-spacing {
    display: flex;
    align-items: center;
    width: 100%;
    gap: 7px;
    padding: 5px 0;
    min-height: 34px;
    margin: 0 0 7px;
    border: 0;
    background: none;
    color: var(--star-accent);
    text-align: left;
    font-size: 13px;
    font-weight: 570;
}
.mention-tools {
    display: flex;
    gap: 6px;
    min-width: 0;
    margin: 6px 0 10px;
}
.site-facts .mention-tools {
    margin-top: 12px;
}
.mention-tools button.action {
    margin: 0;
    gap: 6px;
    padding-inline: 7px;
}
.mention-tools .text-mentions {
    flex: 1;
}
.mention-tools .toggle-arrows {
    width: auto;
    font-size: 13px;
    flex: none;
}
.mention-tools .toggle-arrows[aria-pressed='true'] {
    color: #ffe4a7;
    border-color: #ffd38880;
    background: #edaa3d12;
}
.mention-tools .toggle-arrows:hover {
    color: #fff;
    border-color: currentColor;
}
.mention-tools .map-icon {
    flex: none;
}
.planet-spacing:hover {
    color: white;
    text-decoration: underline;
}
.planet-spacing strong {
    font-weight: inherit;
}
.planet-spacing span {
    margin-left: auto;
    font-size: 12px;
    color: var(--star-muted);
    font-weight: 440;
    white-space: nowrap;
}
@container galaxy-rail (width < 348px) {
    .mention-tools .toggle-arrows {
        min-width: 42px;
    }
    .mention-tools .toggle-arrows span {
        display: none;
    }
    .mention-tools .text-mentions {
        font-size: 13px;
        overflow-wrap: normal;
    }
    .planet-spacing:has(span) {
        display: grid;
        grid-template-columns: auto 1fr auto;
        row-gap: 1px;
    }
    .planet-spacing span {
        grid-column: 2;
        grid-row: 2;
        margin-left: 0;
    }
}
@container galaxy-rail (width < 286px) {
    .mention-tools .text-mentions .map-icon,
    .site-facts .planet-spacing .map-icon:first-child {
        display: none;
    }
    .mention-tools button.action {
        padding-inline: 4px;
    }
}
.planet-spacing span::before,
.district-plots button[data-far-side]::after {
    content: '';
    display: inline-block;
    width: 9px;
    height: 9px;
    border-radius: 50%;
    border: 1px solid #c2def3;
    background: linear-gradient(90deg, #041120 50%, #c2def3 50%);
    margin-right: 4px;
}
.district-plots button[data-far-side] {
    position: relative;
}
.district-plots button[data-far-side]::after {
    position: absolute;
    top: 3px;
    right: 3px;
    margin: 0;
    box-shadow: 0 0 0 1px #061322;
}
.district h3 span,
.signal-key strong {
    font: 500 13px var(--star-mono);
    color: var(--star-muted);
}
.district-plots {
    display: grid;
    grid-template-columns: repeat(auto-fill, minmax(54px, 1fr));
    gap: 6px;
}
.district-plots button {
    display: grid;
    justify-items: center;
    align-items: center;
    gap: 2px;
    padding: 4px 1px 3px;
    border: 1px solid color-mix(in srgb, var(--signal) 29%, transparent);
    border-bottom: 2px solid var(--signal);
    background: linear-gradient(155deg, color-mix(in srgb, var(--signal) 13%, #071322), #08131f);
    border-radius: 5px;
    color: var(--signal);
    font: 600 12px var(--star-mono);
}
.district-plots svg {
    max-width: 90%;
}
.district-plots i,
.signal-key i {
    font: 600 14px/1 var(--star-mono);
    color: var(--signal);
    margin-right: 4px;
}
.district-plots button:hover,
.district-plots button[aria-pressed='true'] {
    border-color: var(--signal);
    box-shadow: inset 0 0 24px color-mix(in srgb, var(--signal) 25%, transparent);
}
.district-plots button.selected {
    border-color: var(--signal);
    box-shadow: inset 0 0 0 2px var(--signal);
}
.district-plots button[data-ruler-origin] {
    outline: 1px dashed white;
    outline-offset: 1px;
}
.district-plots:has(.selected) button:not(.selected, :hover, :focus, [data-ruler-origin]) {
    background: #071221;
}
.district-plots button.matched {
    outline: 2px solid #ffdc8f;
}
.signal-key {
    margin-top: 20px;
    padding-top: 12px;
    border-top: 1px solid var(--star-edge);
}
.signal-key > div {
    display: grid;
    grid-template-columns: 26px 1fr auto;
    align-items: center;
    margin: 6px 0;
    font-size: 13px;
}
.signal-key i {
    text-align: center;
    font-size: 17px;
}
.site-facts {
    margin-top: 12px;
    padding: 6px 12px 14px;
    font-size: 14px;
    background: #0d1e30;
    border: 1px solid var(--star-edge);
    border-top: 2px solid var(--signal);
    border-radius: 5px;
}
.building-heading {
    display: flex;
    align-items: center;
    color: var(--signal);
}
.run-experiment {
    display: flex;
    align-items: center;
    justify-content: center;
    width: 100%;
    gap: 8px;
    min-height: 40px;
    margin-block: 12px;
    border: 1px solid var(--signal);
    color: var(--star-ink);
    background: color-mix(in srgb, var(--signal) 10%, transparent);
    font-size: 14px;
    font-weight: 600;
}
.run-experiment .map-icon {
    color: var(--signal);
}
.building-heading span {
    margin-right: auto;
    font: 500 12px/1.4 var(--star-mono);
}
.site-facts h3 {
    font-size: 17px;
    margin: 6px 0;
    line-height: 1.36;
}
.site-facts .action {
    margin-top: 12px;
}
.site-facts .action + h4,
.site-facts .mention-tools + h4 {
    margin-top: 20px;
}
@media (max-width: 730px) {
    .district-plots {
        grid-template-columns: repeat(auto-fill, minmax(48px, 1fr));
    }
    .district-plots svg {
        height: 33px;
    }
}
</style>
