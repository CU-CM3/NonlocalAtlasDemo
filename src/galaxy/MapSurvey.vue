<script setup>
import { computed } from 'vue';
import { relationTypes } from '../paper-relations.js';
import { countLabel, resultTypes } from './atlas.js';
import { surveyBundle } from './survey.js';
import { previewLabels } from './paperLabels.js';
import { placeCallout } from './callout.js';
import { mentionFields } from './mentions.js';
import MarkedPassage from './MarkedPassage.vue';
import BuildingIcon from './BuildingIcon.vue';
import MapCallout from './MapCallout.vue';
import MapIcon from './MapIcon.vue';

const { target, view, layout, obstacles, shortcut, traces, labelPeers } = defineProps( {
    target: Object,
    view: Object,
    layout: Object,
    obstacles: Array,
    shortcut: String,
    traces: Array,
    labelPeers: Boolean,
} );
const small = computed( () => layout.height < 418 || layout.width < 560 );
// A small screen can group an entire system into one touch target.
// Leave its full circle clear, even if only two lines of text will fit.
const gap = computed( () => {
    const { x, y, r } = target.anchor;
    return {
        x: Math.max( x, layout.width - x ) - r - 16,
        y: Math.max( y, layout.height - y ) - r - 16,
    };
} );
const body = computed( () => target.body );
const planet = computed( () => body.value?.planet );
const data = computed( () => target.summary );
const check = computed( () => view.checks?.byKey.get( body.value?.key ) );
const bundle = computed( () => target.line?.bundle );
const partial = computed( () => traces && traces.length < data.value?.links );
// Try the illustrated card first. Allow for a wrapped title, and use the
// narrower strip of text if the card would hide a link or need a long leader.
const paperCard = computed( () => {
    if ( !data.value?.rows?.length || view.level !== 'galaxy' || view.checks || layout.width < 302 )
        return;
    const height = 218 + 21 * data.value.rows.length + ( partial.value ? 22 : 0 );
    if ( !small.value && placeCallout( layout, target.anchor, { width: 234, height }, obstacles, 600 ) )
        return 'full';
    if ( layout.height >= 116 && ( gap.value.x >= 282 || gap.value.y >= 116 ) ) return 'compact';
} );
const showRows = computed( () => !!paperCard.value );
const compact = computed(
    () =>
        paperCard.value === 'compact' ||
        ( small.value && !!target.passage ) ||
        layout.width < 310 ||
        layout.height < 225 ||
        ( gap.value.x < ( bundle.value ? 314 : 288 ) && gap.value.y < ( small.value ? 175 : 220 ) ),
);
const link = computed( () => target.line?.link );
const record = computed( () => target.record );
const corridor = computed( () => bundle.value && surveyBundle( bundle.value ) );
const passage = computed( () => target.passage );
const quote = computed( () => passage.value?.quotes[ 0 ] );
const showQuote = computed( () => {
    if ( !quote.value || compact.value || small.value ) return false;
    // Keep the complete passage together, including limiting conditions.
    return quote.value.text.length <= 230 && !/[\\$]/.test( quote.value.text );
} );
</script>

<template>
    <MapCallout
        :layout="layout"
        :anchor="target.anchor"
        :obstacles="obstacles"
        :tint="passage ? '#ffe4a7' : body?.color || target.line.color"
        :data-survey="target.key"
        :class="{ brief: small, 'compact-note': compact, 'paper-card': showRows }"
        :style="
            passage && compact
                ? { '--note-width': '214px' }
                : showQuote
                  ? { '--note-width': '328px' }
                  : bundle && !compact
                    ? { '--note-width': '314px' }
                    : null
        "
    >
        <template v-if="labelPeers" #labels="{ box }">
            <g
                v-for="label in previewLabels( layout, obstacles, box, body.key, data.peers, traces )"
                :key="label.body.key"
            >
                <path :d="label.line" :stroke="label.body.color" opacity=".7" />
                <text
                    :data-preview-id="label.body.planet.id"
                    :x="label.x"
                    :y="label.y + 4"
                    :fill="label.body.color"
                    text-anchor="middle"
                    class="preview-id"
                >
                    {{ label.body.planet.id }}
                </text>
            </g>
        </template>
        <div v-if="passage" class="link-preview passage-preview">
            <div class="short-name">
                <b>{{ passage.from.code }} mentions {{ passage.to.code }}</b>
                <span>{{ target.distance.toFixed( 1 ) }}°</span>
            </div>
            <template v-if="!compact">
                <div class="area">{{ mentionFields[ quote.key ] }} · {{ passage.number }}</div>
                <div v-if="showQuote" class="excerpt"><MarkedPassage :quote="quote" /></div>
                <div v-else class="detail">Select the arrow to read the passage.</div>
            </template>
        </div>
        <div v-else-if="record" class="link-preview record-preview">
            <div class="short-name">
                <b>{{ record.from }} {{ record.mention ? '→' : '—' }} {{ record.to }}</b>
                <span>
                    {{ record.mention ? 'Text mention' : relationTypes[ record.link.type ].label }}
                </span>
            </div>
            <template v-if="!compact">
                <div v-for="pin in [ target.line.a, target.line.b ]" :key="pin.key" class="area">
                    <b>{{ pin.key }}</b>
                    {{ pin.site.building.label || pin.planet.name }}
                    <span>{{ pin.site.signal.symbol }}</span>
                </div>
                <div class="detail">
                    {{
                        record.mention
                            ? 'Select the arrow to read the passage.'
                            : 'Select the line to check both sources.'
                    }}
                </div>
            </template>
        </div>
        <div v-else-if="link" class="link-preview">
            <div class="short-name">
                <b>{{ link.from }} {{ target.line.directed ? '→' : '—' }} {{ link.to }}</b>
                <span>{{ relationTypes[ link.type ].label }}</span>
            </div>
            <template v-if="!compact">
                <div v-for="paper in target.papers" :key="paper.id" class="area">
                    <b>{{ paper.id }}</b>
                    {{ paper.name }}
                    <span>{{ paper.paper.year }}</span>
                </div>
                <div class="detail">
                    {{
                        link.basis === 'source_explicit'
                            ? 'The source states this link.'
                            : 'The Atlas compares these papers.'
                    }}
                </div>
            </template>
        </div>
        <div v-else-if="compact" class="summary">
            <template v-if="bundle">
                <b>
                    {{ countLabel( bundle.links.length, 'link' ) }} ·
                    {{ countLabel( corridor.pairs, 'paper pair' ) }}
                </b>
                <div class="short-counts">
                    <span>{{ bundle.flow.forward + bundle.flow.reverse }} directed</span>
                    <span>{{ bundle.flow.undirected }} undirected</span>
                </div>
            </template>
            <template v-else>
                <div class="short-name">
                    <b>
                        {{ planet ? planet.id : countLabel( data.planets, 'paper' ) }}
                        <template v-if="showRows">· {{ planet.paper.year }}</template>
                    </b>
                    <span>{{ ( planet || body.system ).name }}</span>
                </div>
                <div v-if="body.inactive">First paper in {{ body.firstYear }}</div>
                <div v-else-if="check" class="short-counts">
                    <span>{{ countLabel( check.total, 'result' ) }}</span>
                    <span
                        v-for="part in check.sectors"
                        :key="part.key"
                        :style="{ color: part.signal.color }"
                    >
                        {{ part.signal.symbol }} {{ part.n }}
                    </span>
                </div>
                <template v-else>
                    <div class="short-counts">
                        <span>{{ countLabel( data.theorems, 'theorem' ) }}</span>
                        <span>{{ data.other }} other theory</span>
                        <span>{{ data.numerical }} numerical</span>
                    </div>
                    <div v-if="showRows || gap.y >= 65">
                        {{ countLabel( data.links, 'link' ) }} ·
                        {{
                            planet
                                ? countLabel( data.peers.size, 'other paper' )
                                : body.members
                                  ? 'between systems'
                                  : data.internal + ' within this system'
                        }}
                        <template v-if="partial">
                            · {{ countLabel( traces.length, 'line' ) }} shown
                        </template>
                    </div>
                </template>
            </template>
        </div>
        <template v-else-if="bundle">
            <div class="survey-id">
                <MapIcon name="routes" />
                {{ countLabel( bundle.links.length, 'link' ) }}
                <span>·</span>
                {{ countLabel( corridor.pairs, 'paper pair' ) }}
            </div>
            <div
                v-for="( system, i ) in [ bundle.first, bundle.second ]"
                :key="system.name"
                class="area"
            >
                <b :style="{ color: system.color }">{{ i ? 'B' : 'A' }}</b>
                {{ system.name }}
            </div>
            <div class="route-rows">
                <div
                    v-for="row in corridor.rows"
                    :key="row.type"
                    :data-flow="row.type"
                    :style="{ color: row.color }"
                >
                    <span>{{ row.label }}</span>
                    <b v-if="row.forward">A → B {{ row.forward }}</b>
                    <b v-if="row.reverse">B → A {{ row.reverse }}</b>
                    <b v-if="row.undirected">A — B {{ row.undirected }}</b>
                </div>
            </div>
        </template>
        <template v-else>
            <div class="survey-id">
                <template v-if="planet">
                    <MapIcon name="galaxy" />
                    {{ planet.id }} · {{ planet.paper.year }}
                    <span v-if="body.ring">Core paper</span>
                </template>
                <template v-else>
                    <MapIcon name="star" />
                    <template v-if="body.members">{{ data.planets }} of</template>
                    {{
                        countLabel(
                            body.members ? body.system.planets.length : data.planets,
                            'paper',
                        )
                    }}
                    <span v-if="!body.inactive">
                        {{ data.firstYear }}
                        <template v-if="data.firstYear !== data.lastYear">
                            –{{ data.lastYear }}
                        </template>
                    </span>
                </template>
            </div>
            <strong>{{ ( planet || body.system ).name }}</strong>
            <div v-if="body.inactive" class="detail">First paper in {{ body.firstYear }}</div>
            <template v-else-if="check">
                <div class="detail">
                    {{ resultTypes[ view.checks.section ] }} ·
                    <template v-if="view.checks.status">{{ check.count }} of</template>
                    {{ countLabel( check.total, 'result' ) }}
                </div>
                <div v-if="check.total" class="route-rows">
                    <div
                        v-for="part in check.sectors"
                        :key="part.key"
                        :data-tally="part.key"
                        :style="{ color: part.signal.color }"
                    >
                        <span>{{ part.signal.symbol }} {{ part.label }}</span>
                        <b>{{ part.n }}</b>
                    </div>
                </div>
            </template>
            <template v-else>
                <div
                    v-if="planet && ( view.level === 'galaxy' || view.topic ) && !small"
                    class="detail"
                >
                    {{ planet.system }}
                </div>
                <div class="districts">
                    <div>
                        <BuildingIcon section="theory" theorem />
                        <b>{{ data.theorems }}</b>
                        <span>{{ data.theorems === 1 ? 'Theorem' : 'Theorems' }}</span>
                    </div>
                    <div>
                        <BuildingIcon section="theory" />
                        <b>{{ data.other }}</b>
                        <span>Other theory</span>
                    </div>
                    <div>
                        <BuildingIcon section="numerical" />
                        <b>{{ data.numerical }}</b>
                        <span>Numerical</span>
                    </div>
                </div>
                <div v-if="planet" class="detail">
                    {{ countLabel( data.links, 'link' ) }} ·
                    {{ countLabel( data.peers.size, 'paper' ) }}
                    <span v-if="shortcut && !small">
                        <kbd>Shift</kbd>
                        + {{ shortcut }}
                    </span>
                </div>
                <div v-else-if="body.members" class="detail">
                    {{ countLabel( data.links, 'link' ) }} between these systems
                </div>
                <div v-else class="detail">
                    {{ countLabel( data.internal, 'internal link' ) }} ·
                    {{ data.links - data.internal }} to other systems
                </div>
            </template>
        </template>
        <div v-if="showRows" class="route-rows paper-rows">
            <div
                v-for="row in data.rows"
                :key="row.type"
                :data-paper-flow="row.type"
                :style="{ color: row.color }"
            >
                <svg
                    v-if="!compact"
                    width="24"
                    height="12"
                    fill="none"
                    stroke="currentColor"
                    stroke-width="1.7"
                    aria-hidden="true"
                >
                    <path d="M1 6H23" :stroke-dasharray="row.dash" />
                    <path v-if="row.directed" d="M17 1 23 6 17 11" />
                </svg>
                <span v-if="!compact || row.type !== 'citation'">{{ row.label }}</span>
                <b v-if="row.forward">
                    {{ row.type === 'citation' ? 'Cites' : 'Uses' }} {{ row.forward }}
                </b>
                <b v-if="row.reverse">
                    {{ row.type === 'citation' ? 'Cited by' : 'Used by' }} {{ row.reverse }}
                </b>
                <b v-if="row.undirected">{{ row.undirected }}</b>
            </div>
            <div v-if="partial && !compact" class="detail">
                {{ traces.length }} of {{ data.links }} lines shown at this zoom
            </div>
        </div>
    </MapCallout>
</template>

<style scoped>
.preview-id {
    font: 650 12px var(--star-mono);
    stroke: #041020;
    stroke-width: 4px;
    stroke-linejoin: round;
    paint-order: stroke;
}
.summary {
    line-height: 16px;
}
.summary b,
.link-preview b {
    color: var(--tint);
}
.link-preview .area b {
    width: 26px;
}
.record-preview .area b {
    width: 54px;
}
.link-preview .area span {
    color: #c9dce9;
    margin-left: auto;
}
.link-preview .short-name {
    color: var(--tint);
    justify-content: space-between;
}
.link-preview .detail {
    border-top: 1px solid var(--star-edge);
    padding-top: 5px;
}
.excerpt {
    margin-top: 6px;
    font-size: 14px;
    line-height: 1.45;
    overflow-wrap: anywhere;
}
.short-name,
.short-counts {
    display: flex;
    gap: 8px;
    align-items: baseline;
    white-space: nowrap;
}
.short-name span {
    font-weight: 600;
    text-overflow: ellipsis;
    overflow: hidden;
}
.short-counts {
    justify-content: space-between;
    color: #c9dce9;
    letter-spacing: -0.015em;
    gap: 3px;
}
.survey-id,
.area,
.detail,
.route-rows > div {
    display: flex;
    gap: 6px;
    align-items: center;
}
.survey-id,
b,
kbd {
    font: 600 12px var(--star-mono);
}
.survey-id {
    color: var(--tint);
    letter-spacing: 0.055em;
    text-transform: uppercase;
    margin-bottom: 5px;
}
.survey-id span:last-child,
.detail span {
    margin-left: auto;
}
strong {
    display: block;
    font-size: 17px;
    line-height: 1.2;
    text-wrap: balance;
}
.area {
    font-size: 13px;
    font-weight: 560;
    margin-top: 3px;
}
.area b {
    width: 17px;
    flex: none;
}
.detail {
    margin-top: 5px;
    color: #c9dce9;
}
.detail span {
    color: var(--tint);
    white-space: nowrap;
}
kbd {
    border: 1px solid var(--star-edge);
    border-radius: 3px;
    padding: 1px 4px;
}
.route-rows,
.districts {
    margin-top: 9px;
    border-top: 1px solid var(--star-edge);
    padding-top: 5px;
}
.route-rows > div {
    padding-block: 2px;
}
.route-rows span {
    margin-right: auto;
}
.route-rows b {
    white-space: nowrap;
}
.paper-rows b {
    font-family: inherit;
}
.paper-rows b + b {
    margin-left: 5px;
}
.districts {
    display: grid;
    grid-template-columns: 1fr 1.12fr 1fr;
    text-align: center;
    margin-bottom: 9px;
    padding-bottom: 8px;
    border-bottom: 1px solid var(--star-edge);
}
.districts > div + div {
    border-left: 1px solid var(--star-edge);
}
.districts svg {
    color: var(--tint);
    width: 35px;
    height: 29px;
    vertical-align: middle;
    margin-right: 5px;
}
.districts b {
    font-size: 15px;
    vertical-align: middle;
}
.districts span {
    display: block;
    margin-top: 2px;
    color: #c9dce9;
}
.brief .districts svg {
    display: none;
}
.brief .districts,
.brief .route-rows {
    margin-block: 4px;
    padding-block: 3px;
}
.brief strong {
    font-size: 14px;
}
.brief .area {
    font-size: 12px;
}
.brief .survey-id,
.brief .detail {
    margin-block: 2px;
}
.paper-card {
    --note-width: 234px;
}
.paper-card :deep(.chart-note) {
    padding: 10px;
}
.paper-card.compact-note {
    --note-width: 282px;
}
.paper-card.compact-note :deep(.chart-note) {
    padding: 6px 9px;
}
.compact-note .paper-rows {
    display: flex;
    flex-wrap: wrap;
    justify-content: space-between;
    gap: 1px 9px;
    margin: 2px 0 0;
    padding: 2px 0 0;
}
.compact-note .paper-rows > div {
    padding: 0;
}
@media (max-width: 380px), (max-height: 480px) {
    .paper-card.compact-note :deep(.chart-note) {
        padding-block: 2px;
    }
    .paper-card .summary,
    .compact-note .paper-rows,
    .compact-note .paper-rows b {
        line-height: 14px;
    }
    .compact-note .paper-rows {
        row-gap: 0;
        margin-top: 0;
        padding-top: 0;
    }
}
.paper-card .summary .short-name {
    display: block;
    white-space: normal;
}
.paper-card .short-name b {
    margin-right: 5px;
}
.paper-card .detail {
    gap: 3px;
}
.paper-card .districts svg {
    width: 30px;
}
.paper-card .districts {
    margin-block: 6px;
    padding-block: 4px;
}
</style>
