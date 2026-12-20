<script setup>
import { computed } from 'vue';
import { confidenceExplanations, confidenceLabels } from '../contributions.js';
import { checkSections, countLabel, sourceKinds } from './atlas.js';
import { checkPath, inspectionPath, linkedPath, mentionPath, planetPath } from './location.js';
import { startingResult } from './resultLinks.js';
import MapIcon from './MapIcon.vue';
import BuildingIcon from './BuildingIcon.vue';
import DesignOptions from './DesignOptions.vue';
import { designByKey } from './resultLabels.js';

const { checks, system, network, mentionPlanets } = defineProps( {
    checks: Object,
    system: Object,
    network: Object,
    mentionPlanets: Array,
} );
const allResults = computed(
    () =>
        !system &&
        !checks.matchesOnly &&
        !checks.basis &&
        !checks.status &&
        checks.section === 'all',
);
const mentions = computed( () => mentionPlanets.reduce( ( n, p ) => n + p.mentions.length, 0 ) );
const emit = defineEmits( [ 'visit', 'preview' ] );
const unit = computed( () => ( system ? 'paper' : 'system' ) );
const present = computed( () => checks.rows.filter( ( row ) => row.count ).length );
const design = computed( () => designByKey.get( checks.section ) );
const indexed = computed( () => checks.results.filter( ( site ) => site.building.indexed ).length );
const sources = computed( () =>
    Object.entries( sourceKinds )
        .filter( ( [ key ] ) => checks.sources.has( key ) || checks.basis === key )
        .map( ( [ key, label ] ) => ( { key, label, n: checks.sources.get( key ) || 0 } ) ),
);
const notes = {
    text: 'Full text identifies the source of the statement. The colors show its check status.',
    abstract:
        'These contributions come from abstracts. Check the full paper for assumptions and proof details.',
    excerpt: 'The Atlas uses a section excerpt from the publisher. Check its scope in the paper.',
    example: 'The Atlas supplies this example. Its numerical check covers only the example.',
    other: 'See the source details for each result.',
};
function select( key ) {
    emit(
        'visit',
        checkPath( checks.section, checks.status === key ? '' : key, system, checks.basis ),
    );
}
</script>

<template>
    <div class="checks">
        <h2>{{ system?.name || 'Result checks' }}</h2>
        <p v-if="checks.matchesOnly" class="subtle">
            This view includes only the results from your map search.
        </p>
        <label>
            <span>Show</span>
            <select
                :value="checks.section"
                aria-label="Result type"
                @change="emit( 'visit', checkPath( $event.target.value, '', system, checks.basis ) )"
            >
                <option v-for="( name, key ) in checkSections" :key="key" :value="key">
                    {{ name }}
                </option>
                <DesignOptions />
            </select>
        </label>
        <label v-if="sources.length">
            <span>Source</span>
            <select
                :value="checks.basis"
                aria-label="Result source"
                @change="
                    emit(
                        'visit',
                        checkPath( checks.section, checks.status, system, $event.target.value ),
                    )
                "
            >
                <option value="">All sources</option>
                <option v-for="{ key, label, n } in sources" :value="key" :key="key">
                    {{ label }} · {{ n }}
                </option>
            </select>
        </label>
        <div v-if="design" :data-check-design="design.key" class="design">
            <BuildingIcon :section="design.section" :design="design.design" />
            <div>
                {{ design.name }} · {{ design.detail }}
                <small v-if="design.key === 'figure' || design.key === 'table'">
                    For a record with both, select Figure and table.
                </small>
                <small v-else-if="design.key === 'numbered-example'">
                    These examples have numbers in the paper.
                </small>
                <small v-else-if="design.key === 'grouped-theorem'">
                    Each record groups a theorem with a second result.
                </small>
                <small v-else-if="design.key === 'lemma'">
                    For a lemma that shares a record with a theorem, select Grouped theorem.
                </small>
            </div>
        </div>
        <p role="status" class="total">
            {{ checks.status ? checks.count + ' of ' : ''
            }}{{ countLabel( checks.total, 'result' ) }} · {{ countLabel( present, unit ) }}
        </p>
        <div role="group" aria-label="Highlight one check status" class="statuses">
            <button
                v-for="sector in checks.sectors"
                :key="sector.key"
                :data-check="sector.key"
                :style="{ '--signal': sector.signal.color }"
                :aria-pressed="checks.status === sector.key"
                @click="select( sector.key )"
            >
                <b aria-hidden="true">{{ sector.signal.symbol }}</b>
                {{ sector.label }}
                <strong>{{ sector.n }}</strong>
            </button>
            <button v-if="checks.status" class="clear" @click="select( checks.status )">
                Clear status filter
            </button>
        </div>
        <p v-if="checks.status" class="subtle">
            {{ confidenceLabels[ checks.status ] }} · {{ confidenceExplanations[ checks.status ] }}
        </p>
        <p v-else-if="checks.total" class="subtle">
            Select a status to highlight it. Each arc shows the share of results with that status.
            AI assessments are provisional.
        </p>
        <p v-if="!checks.count" class="subtle">No results match this selection.</p>
        <p v-else-if="checks.basis" class="subtle">{{ notes[ checks.basis ] }}</p>
        <p v-if="checks.section === 'theorem' && checks.count" class="subtle">
            One theorem record can cover several numbered results. The paper indexes list
            {{ indexed }} of these {{ checks.count }} records.
        </p>
        <p v-else-if="checks.section === 'indexed'" class="subtle">
            Each record here also appears in a paper's theorem index. Select Theorem records to
            include papers without an index.
        </p>
        <button
            v-if="allResults && network.rows.length"
            type="button"
            class="action secondary result-links"
            @click="emit( 'visit', linkedPath( startingResult( network.rows ) ) )"
        >
            <MapIcon name="citations" />
            {{ countLabel( network.rows.length, 'result' ) }} in links
            <MapIcon name="next" />
        </button>
        <button
            v-if="allResults && mentions"
            class="action secondary text-mentions"
            type="button"
            @click="emit( 'visit', mentionPath() )"
        >
            <MapIcon name="book" />
            {{ countLabel( mentions, 'text mention' ) }} within papers
            <MapIcon name="next" />
        </button>
        <h3>{{ system ? 'Papers' : 'Systems' }}</h3>
        <ul>
            <li v-for="row in checks.rows" :key="row.key">
                <button
                    class="check-row"
                    :data-breakdown="row.key"
                    @pointerenter="$event.pointerType !== 'touch' && emit( 'preview', row.key )"
                    @pointerleave="emit( 'preview', '' )"
                    @focus="emit( 'preview', row.key )"
                    @blur="emit( 'preview', '' )"
                    @click="emit( 'visit', inspectionPath( checks, row ) )"
                >
                    <span>
                        {{ row.system ? row.system.name : row.planet.id + ' · ' + row.planet.name }}
                    </span>
                    <strong>{{ checks.status ? row.count + ' / ' : '' }}{{ row.total }}</strong>
                    <MapIcon name="next" />
                    <span class="check-bar">
                        <span
                            v-for="part in row.sectors"
                            :key="part.key"
                            :title="part.label + ' · ' + part.n"
                            :style="{
                                width: ( part.n / row.total ) * 100 + '%',
                                background: part.signal.color,
                                opacity: checks.status && checks.status !== part.key ? 0.24 : 1,
                            }"
                        >
                            <span class="sr-only">{{ part.label }} · {{ part.n }}</span>
                        </span>
                    </span>
                </button>
                <div v-if="row.planet && row.count" class="result-codes">
                    <button
                        v-for="site in row.results"
                        :key="site.code"
                        :data-result="site.claim.id"
                        :style="{ color: site.signal.color }"
                        :title="site.textTitle"
                        :aria-label="
                            row.planet.id +
                            ' · ' +
                            site.code +
                            ' · ' +
                            site.textTitle +
                            ' · ' +
                            site.statusLabel
                        "
                        @click="emit( 'visit', planetPath( row.planet, site ) )"
                    >
                        {{ site.signal.symbol }} {{ site.code }}
                    </button>
                </div>
            </li>
        </ul>
    </div>
</template>

<style scoped>
.checks label,
.statuses button,
.check-bar,
.result-codes {
    display: flex;
    align-items: center;
}
label {
    gap: 8px;
    margin-top: 16px;
    color: var(--star-muted);
}
label + label {
    margin-top: 6px;
}
label > span {
    width: 49px;
}
select {
    flex: 1;
    min-width: 0;
    text-overflow: ellipsis;
    padding: 8px 10px;
    background-color: #0e2134;
    color: var(--star-ink);
    border: 1px solid var(--star-edge);
    border-radius: 6px;
}
.total {
    margin: 16px 0 10px;
    font-weight: 600;
}
.design {
    display: flex;
    align-items: center;
    gap: 10px;
    padding: 8px 0;
    margin-top: 9px;
    color: var(--star-ink);
    font-size: 14px;
    border-bottom: 1px solid var(--star-edge);
}
.design svg {
    flex: none;
    width: 44px;
    height: 36px;
    color: #bad8ea;
}
.design small {
    display: block;
    color: var(--star-muted);
    font-size: 13px;
    margin-top: 2px;
}
.design + .total {
    margin-top: 9px;
}
.statuses {
    display: grid;
    gap: 5px;
}
.checks button {
    background: transparent;
    color: inherit;
    text-align: left;
}
.statuses button {
    width: 100%;
    gap: 7px;
    padding: 8px 10px;
    font-size: 13px;
    border: 1px solid var(--star-edge);
}
.statuses button[aria-pressed='true'] {
    color: var(--signal);
    border-color: var(--signal);
    background: color-mix(in srgb, var(--signal) 10%, transparent);
}
.statuses b {
    width: 18px;
    text-align: center;
    color: var(--signal);
    font-size: 16px;
}
strong {
    margin-left: auto;
    font: 600 13px var(--star-mono);
    color: var(--signal, var(--star-muted));
}
.statuses .clear {
    border: none;
    color: var(--star-accent);
    padding-left: 0;
}
h3 {
    margin-bottom: 4px;
    font-size: 16px;
}
ul {
    margin: 0;
    padding: 0;
    list-style: none;
}
li {
    border-top: 1px solid var(--star-edge);
}
.check-row {
    width: 100%;
    display: grid;
    grid-template-columns: 1fr auto 16px;
    align-items: center;
    gap: 8px 6px;
    border: none;
    padding: 12px 2px;
    font-size: 14px;
}
.check-row .map-icon {
    color: var(--star-accent);
}
.check-bar {
    grid-column: 1 / 3;
    height: 5px;
    background: #122539;
    border-radius: 4px;
    overflow: hidden;
}
.check-bar > span {
    height: 100%;
    box-shadow: inset 1px 0 #0008;
}
.result-codes {
    flex-wrap: wrap;
    gap: 5px;
    margin-bottom: 12px;
}
.result-codes button {
    padding: 7px;
    border: 1px solid var(--star-edge);
    font: 600 12px var(--star-mono);
}
</style>
