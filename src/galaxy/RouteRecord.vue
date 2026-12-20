<script setup>
import { computed, inject } from 'vue';
import { auditCards } from '../item-inspector.js';
import { relationTypes, importanceText, paperText } from '../paper-relations.js';
import { rich } from '../reading.js';
import { comparisonHref, linkHref } from '../router/index.js';
import { countLabel, lanes } from './atlas.js';
import { comparePath, linkedPath, neighborPath, planetPath, resultChoice } from './location.js';
import { requestedAddress } from './travel.js';
import MapIcon from './MapIcon.vue';
import RouteList from './RouteList.vue';

const { atlas, link, links, ends } = defineProps( {
    atlas: Object,
    link: Object,
    links: Array,
    ends: Array,
} );
const emit = defineEmits( [ 'visit', 'open' ] );
const requested = inject( requestedAddress, () => '' );
function select( side, index ) {
    const site = ends[ side ].sites[ index ];
    emit( 'visit', resultChoice( atlas, requested(), ends, side, site, link ) );
}
const compare = computed( () => {
    const [ a, b ] = ends.map( ( end ) => end.current );
    return a && b ? comparisonHref( a, b ) : null;
} );
const others = computed( () => links.filter( ( row ) => row.id !== link.id ) );
const linked = computed( () => ends.map( ( end ) => atlas.network.bySite.get( end.current ) ) );
const type = relationTypes[ link.type ];
const locators = ( link.sources || [] ).filter( ( source ) => source.locator );
const general = locators.filter( ( source ) => !source.claimIds?.length );
const checks = computed( () => atlas.referenceChecks.get( link.id ) || [] );
const unresolved = computed( () => checks.value.some( ( row ) => row.result === 'unresolved' ) );
function specific( planet, result ) {
    return locators.filter(
        ( source ) => source.paperId === planet.id && source.claimIds?.includes( result.claim.id ),
    );
}
</script>

<template>
    <div class="link-log" :style="{ '--route': lanes[ link.type ].color }">
        <div class="section-tag">{{ importanceText( link ) }}</div>
        <h2>{{ type.label }}</h2>
        <div class="endpoints-line">
            <template v-for="( { planet }, index ) in ends" :key="planet.id">
                <span v-if="index" aria-hidden="true">{{ type.directed ? '→' : '—' }}</span>
                <button
                    :style="{ '--tint': planet.color }"
                    @click="emit( 'visit', planetPath( planet ) )"
                >
                    {{ planet.name }}
                    <small>
                        <span>{{ planet.id }} · {{ planet.paper.year }}</span>
                        <span class="record-count">
                            {{ countLabel( planet.sites.length, 'result' ) }}
                        </span>
                    </small>
                    <span v-if="ends[ 0 ].planet.system !== ends[ 1 ].planet.system" class="area">
                        {{ planet.system }}
                    </span>
                </button>
            </template>
        </div>
        <p class="subtle">{{ type.description }}</p>
        <h3 v-if="link.type !== 'citation'">{{ paperText( link.label, atlas.items ) }}</h3>
        <p v-html="rich( paperText( link.detail, atlas.items ) )"></p>
        <p class="subtle">
            {{
                link.basis === 'source_explicit'
                    ? 'The source states this link.'
                    : 'The Atlas compares these papers.'
            }}
        </p>
        <div v-if="general.length" class="locators">
            <div v-for="( source, i ) in general" :key="i" :data-source-paper="source.paperId">
                <b>{{ source.paperId }}</b>
                {{ source.locator }}
            </div>
        </div>
        <details v-if="checks.length" class="reference-checks">
            <summary>
                Reference checks · {{ checks.length }}
                <span v-if="unresolved">Unresolved check</span>
            </summary>
            <p class="subtle">
                These checks identify a citation. They do not assess the results in either paper.
            </p>
            <div v-html="auditCards( checks, atlas.items )"></div>
        </details>
        <a
            class="action"
            :href="linkHref( link.id )"
            @click.left.exact.prevent="emit( 'open', linkHref( link.id ), $event.currentTarget )"
        >
            Open link and sources
            <MapIcon name="open" />
        </a>
        <button
            type="button"
            class="compare-surfaces"
            @click="
                emit(
                    'visit',
                    comparePath(
                        link.from,
                        link.to,
                        ends.map( ( end ) => end.current ),
                    ),
                )
            "
        >
            <MapIcon name="compare" />
            Compare surfaces
        </button>
        <section v-if="ends.some( ( end ) => end.sites.length )" class="route-sources">
            <h4>Results in the sources</h4>
            <p class="subtle">Each building marks one result from the sources for this link.</p>
            <template v-for="( { planet, sites, current }, i ) in ends" :key="planet.id">
                <div v-if="sites.length" class="source-pick">
                    <span>{{ planet.id }}</span>
                    <select
                        v-if="sites.length > 1"
                        :value="sites.indexOf( current )"
                        @change="select( i, $event.target.selectedIndex )"
                        :aria-label="'Choose a result from ' + planet.name"
                    >
                        <option v-for="( row, j ) in sites" :key="row.code" :value="j">
                            {{ row.code }} · {{ row.building.label }} · {{ row.textTitle }}
                        </option>
                    </select>
                    <span v-else>{{ sites[ 0 ].code }} · {{ sites[ 0 ].building.label }}</span>
                    <button @click="emit( 'visit', planetPath( planet, current ) )">
                        <span>
                            <span v-html="rich( current.claim.title )"></span>
                            <small :style="{ color: current.signal.color }">
                                {{ current.signal.symbol }} {{ current.statusLabel }} · Version
                                {{ current.claim.version }}
                            </small>
                        </span>
                        <MapIcon name="next" />
                    </button>
                    <div
                        v-for="( source, j ) in specific( planet, current )"
                        :key="j"
                        class="locator"
                        :data-locator="current.claim.id"
                    >
                        {{ source.locator }}
                    </div>
                </div>
            </template>
            <a
                v-if="compare"
                class="action secondary"
                :href="compare"
                @click.left.exact.prevent="emit( 'open', compare, $event.currentTarget )"
            >
                Compare selected results
                <MapIcon name="open" />
            </a>
            <button
                v-if="linked.every( Boolean )"
                type="button"
                class="action secondary result-links"
                @click="emit( 'visit', linkedPath( ...linked ) )"
            >
                <MapIcon name="citations" />
                Map links for {{ linked[ 0 ].planet.id }} {{ linked[ 0 ].site.code }}
                <MapIcon name="next" />
            </button>
        </section>
        <section v-if="others.length">
            <h4>Other links between these papers</h4>
            <RouteList :atlas="atlas" :links="others" @visit="emit( 'visit', $event )" />
        </section>
        <section>
            <h4>Explore nearby papers</h4>
            <div class="next-orbits">
                <button
                    v-for="{ planet } in ends"
                    :key="planet.id"
                    :data-refocus="planet.id"
                    type="button"
                    @click="emit( 'visit', neighborPath( planet ) )"
                >
                    <MapIcon name="routes" />
                    {{ planet.id }} links
                </button>
            </div>
        </section>
    </div>
</template>

<style scoped>
.compare-surfaces {
    display: flex;
    align-items: center;
    justify-content: center;
    width: 100%;
    background: none;
    padding: 9px;
    margin-top: 8px;
    gap: 8px;
    color: var(--star-accent);
    font-size: 14px;
    border: 1px solid var(--star-edge);
}
.link-log .section-tag {
    color: var(--route);
}
.link-log h3 {
    font-size: 16px;
    line-height: 1.3;
    margin-bottom: 0;
}
.link-log section {
    margin-top: 24px;
}
.locators,
.locator {
    font-size: 12px;
    color: #c0d1df;
    line-height: 1.5;
}
.locators {
    display: grid;
    gap: 6px;
    margin-bottom: 14px;
    padding-left: 10px;
    border-left: 2px solid var(--route);
}
.locators b {
    color: var(--route);
    margin-right: 5px;
    font: 600 12px var(--star-mono);
}
.reference-checks {
    margin: 0 0 12px;
    border-block: 1px solid var(--star-edge);
}
.reference-checks summary {
    padding: 10px 0;
    cursor: pointer;
}
.reference-checks summary span {
    display: block;
    margin-left: 16px;
    color: #ffcf85;
    font-size: 13px;
}
.reference-checks :deep(.audit-card) {
    border: 1px solid var(--star-edge);
    background: #0c1c2e;
    padding: 12px;
    overflow-wrap: anywhere;
}
.reference-checks :deep(.audit-card small) {
    color: var(--star-muted);
}
.reference-checks :deep(.audit-card a) {
    color: var(--star-accent);
    text-underline-offset: 3px;
}
.reference-checks :deep(.audit-card .badge) {
    background: transparent;
    color: #a4e8de;
    border-color: #40736f;
    padding: 2px 6px;
}
.reference-checks :deep(.audit-card .pending) {
    color: #ffcf85;
    border-color: #8e6d40;
}
.locator {
    grid-column: span 2;
}
.next-orbits {
    display: flex;
    flex-wrap: wrap;
    gap: 8px;
}
.next-orbits button {
    flex: 1;
    display: flex;
    align-items: center;
    justify-content: center;
    gap: 6px;
    color: var(--star-accent);
    font-size: 13px;
    padding: 9px 4px;
    min-width: 94px;
    border-color: var(--star-edge);
    background: #102339;
}
.endpoints-line {
    display: grid;
    grid-template-columns: 1fr auto 1fr;
    align-items: center;
    gap: 10px;
    margin: 16px 0;
    color: var(--route);
    font-size: 20px;
}
.endpoints-line button {
    align-self: stretch;
    min-width: 0;
    border-color: var(--star-edge);
    background: #132638;
    padding: 10px 6px;
    color: #f6fdff;
    font-size: 13px;
    line-height: 1.35;
}
.endpoints-line small {
    color: var(--tint);
    display: flex;
    justify-content: center;
    flex-wrap: wrap;
    gap: 3px 8px;
    font: 11px var(--star-mono);
    margin-top: 5px;
}
.endpoints-line .record-count {
    color: var(--star-ink);
}
.endpoints-line .area {
    display: block;
    color: var(--star-muted);
    margin-top: 5px;
    font-size: 12px;
}
@container galaxy-rail (width < 275px) {
    .endpoints-line {
        grid-template-columns: minmax(0, 1fr);
        gap: 2px;
        margin-block: 8px;
    }
    .endpoints-line button {
        padding: 6px;
    }
    .endpoints-line > span {
        justify-self: center;
        transform: rotate(90deg);
    }
}
.source-pick {
    display: grid;
    grid-template-columns: auto minmax(0, 1fr);
    align-items: center;
    gap: 4px 12px;
    padding: 10px 0;
    color: var(--star-muted);
    border-top: 1px solid var(--star-edge);
    font-size: 13px;
}
.source-pick > span:first-child {
    font: 600 13px var(--star-mono);
    color: var(--route);
}
.source-pick select {
    min-width: 0;
    width: 100%;
    min-height: 35px;
    color: inherit;
    border: 1px solid var(--star-edge);
    padding: 3px 8px;
    background-color: #0d2133;
    text-overflow: ellipsis;
    border-radius: 5px;
}
.source-pick button {
    display: flex;
    align-items: center;
    justify-content: space-between;
    grid-column: span 2;
    border: none;
    text-align: left;
    color: var(--star-accent);
    padding: 7px 0;
    background: transparent;
}
.source-pick button:hover {
    text-decoration: underline;
}
.source-pick button small {
    display: block;
    margin-top: 6px;
    font-size: 12px;
}
</style>
