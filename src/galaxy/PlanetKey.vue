<script setup>
import { computed } from 'vue';
import { confidenceExplanations } from '../contributions.js';
import { countLabel, matchesSection } from './atlas.js';
import { planetPath } from './location.js';
import BuildingIcon from './BuildingIcon.vue';
import BuildingTypes from './BuildingTypes.vue';
import MapIcon from './MapIcon.vue';
import SavePlanetMap from './SavePlanetMap.vue';

const { planet, collection, site, detailed, landed } = defineProps( {
    planet: Object,
    collection: Object,
    site: Object,
    detailed: Boolean,
    landed: Boolean,
} );
const emit = defineEmits( [ 'explain', 'visit' ] );
const scope = computed( () => collection || planet );
const key = computed( () => scope.value.checks.sectors );
function code( row ) {
    return collection ? row.claim.paperId + '/' + row.code : row.code;
}
function address( row ) {
    const world = collection ? collection.byId.get( row.claim.paperId ).planet : planet;
    return planetPath( world, row, landed );
}
const label = computed( () =>
    [
        collection ? 'Checks for saved results' : 'Result checks for ' + planet.id,
        ...key.value.map( ( item ) => item.n + ' ' + item.label ),
    ].join( ' · ' ),
);
const dial = computed(
    () =>
        'conic-gradient(' +
        key.value
            .map(
                ( { signal, n, start } ) =>
                    signal.color + ' 0 ' + ( 100 * ( start + n ) ) / scope.value.checks.total + '%',
            )
            .join( ', ' ) +
        ')',
);
const kinds = computed( () => {
    const { sites } = scope.value;
    const towers = sites.filter( ( row ) => matchesSection( row, 'theorem' ) ).length;
    const dishes = sites.filter( ( row ) => row.section === 'numerical' ).length;
    return [
        { section: 'theory', tower: true, name: 'Theorem records', count: towers },
        { section: 'theory', name: 'Other theory', count: sites.length - towers - dishes },
        { section: 'numerical', name: 'Numerical', count: dishes },
    ];
} );
const groups = computed( () =>
    key.value.map( ( item ) => ( {
        ...item,
        sites: scope.value.sites.filter( ( row ) => row.status === item.key ),
    } ) ),
);
</script>

<template>
    <div v-if="!detailed" class="check-strip">
        <button
            type="button"
            class="planet-checks"
            :class="{ 'long-key': key.length >= 4 }"
            aria-haspopup="dialog"
            :title="label"
            :aria-label="label"
            @click="emit( 'explain' )"
        >
            <span class="dial" aria-hidden="true" :style="{ background: dial }"></span>
            <strong>Checks</strong>
            <span v-if="key.length > 4" class="key-part">
                {{ countLabel( scope.checks.total, 'result' ) }}
            </span>
            <template v-else>
                <span
                    v-for="item in key"
                    :key="item.key"
                    class="key-part"
                    :class="{ current: site?.status === item.key }"
                    :data-key="item.key"
                    :style="{ '--signal': item.signal.color }"
                >
                    <b>{{ item.signal.symbol }} {{ item.n }}</b>
                    <span>{{ item.label }}</span>
                </span>
            </template>
            <MapIcon name="expand" />
        </button>
    </div>
    <div v-else class="planet-legend" tabindex="0" autofocus>
        <p>
            {{ collection ? 'Saved in this map' : planet.name }} ·
            {{ countLabel( scope.checks.total, 'result' ) }}
        </p>
        <div class="kinds">
            <div v-for="kind in kinds" :key="kind.name">
                <BuildingIcon :section="kind.section" :theorem="kind.tower" />
                <span>
                    {{ kind.name }}
                    <b>{{ kind.count }}</b>
                </span>
            </div>
        </div>
        <details class="types" data-types>
            <summary>Buildings by type</summary>
            <p v-if="!collection">Select a type to highlight all its buildings.</p>
            <BuildingTypes
                :sites="scope.sites"
                :site="site"
                :paper-ids="!!collection"
                @show="emit( 'visit', planetPath( planet, null, landed ), { section: $event } )"
                @choose="emit( 'visit', address( $event ) )"
            />
        </details>
        <p>
            Select a code to inspect a building. Each check applies only to the result version it
            covers.
            <template v-if="scope.hasAiReview">AI assessments are provisional.</template>
        </p>
        <SavePlanetMap v-if="planet && !collection" :planet="planet" />
        <section
            v-for="group in groups"
            :key="group.key"
            :style="{ '--signal': group.signal.color }"
        >
            <h3 :data-key="group.key">
                <span>{{ group.signal.symbol }} {{ group.label }}</span>
                <b>{{ group.n }}</b>
            </h3>
            <p>{{ confidenceExplanations[ group.key ] }}</p>
            <div class="site-codes">
                <button
                    v-for="row in group.sites"
                    :key="code( row )"
                    :aria-current="site === row ? 'true' : undefined"
                    :aria-label="code( row ) + ' · ' + row.textTitle + ' · ' + row.statusLabel"
                    :title="row.textTitle + ' · Version ' + row.claim.version"
                    type="button"
                    :data-check-site="code( row )"
                    @click="emit( 'visit', address( row ) )"
                >
                    {{ code( row ) }}
                </button>
            </div>
        </section>
    </div>
</template>

<style scoped>
.check-strip {
    flex: 1;
    min-width: 34px;
    container-type: inline-size;
}
.check-strip .planet-checks {
    gap: 10px;
    color: var(--star-ink);
    font-size: 13px;
    max-width: 100%;
    padding: 4px 8px;
    border: 1px solid var(--star-edge);
    background: #08192c9e;
    border-radius: 7px;
}
.planet-checks .map-icon {
    color: var(--star-muted);
    width: 15px;
}
.dial {
    flex: none;
    width: 21px;
    height: 21px;
    border-radius: 50%;
    mask: radial-gradient(circle, transparent 44%, #000 48%);
}
.key-part {
    display: inline-flex;
    gap: 8px;
    align-items: center;
    border-left: 1px solid var(--star-edge);
    padding-inline: 12px 3px;
    color: #c9d9e4;
}
.key-part b {
    color: var(--signal);
    font: 650 14px var(--star-mono);
}
.key-part.current {
    color: var(--signal);
    font-weight: 600;
}
@container (max-width: 836px) {
    .long-key .key-part span {
        display: none;
    }
}
@container (max-width: 720px) {
    .key-part span {
        display: none;
    }
}
@container (max-width: 435px) {
    .check-strip .planet-checks {
        gap: 6px;
    }
    .key-part {
        padding-inline: 7px 1px;
    }
}
@container (max-width: 330px) {
    .key-part {
        display: none;
    }
}
@container (max-width: 125px) {
    .check-strip .planet-checks {
        gap: 6px;
        padding-inline: 5px;
    }
    .planet-checks .map-icon {
        display: none;
    }
}
@container (max-width: 95px) {
    .check-strip .planet-checks {
        gap: 4px;
        padding-inline: 4px;
        font-size: 12px;
    }
    .dial {
        width: 17px;
        height: 17px;
    }
}
@container (max-width: 80px) {
    .planet-checks strong {
        display: none;
    }
}
.planet-legend {
    overflow-y: auto;
    overscroll-behavior: contain;
    padding: 0 20px 18px;
    color: var(--star-ink);
}
.planet-legend:focus-visible {
    outline-offset: -4px;
}
.kinds {
    display: grid;
    grid-template-columns: repeat(3, minmax(0, 1fr));
    gap: 6px;
    margin: 14px 0;
    color: var(--star-muted);
}
.kinds div {
    display: grid;
    justify-items: center;
    align-content: start;
    gap: 4px;
    text-align: center;
    font-size: 13px;
}
.kinds b {
    color: var(--star-ink);
    font-family: var(--star-mono);
}
.kinds svg {
    height: 40px;
    width: 54px;
    color: #add7ef;
}
.planet-legend section {
    margin-top: 14px;
    border-top: 1px solid var(--star-edge);
    padding-top: 11px;
}
.types summary {
    font-size: 14px;
    color: var(--star-accent);
    cursor: pointer;
    min-height: 36px;
    padding: 7px 0;
}
.types summary:hover {
    text-decoration: underline;
}
.planet-legend h3 {
    display: flex;
    align-items: center;
    justify-content: space-between;
    color: var(--signal);
    font-size: 16px;
    gap: 8px;
    margin: 0;
}
.planet-legend p {
    margin: 5px 0 9px;
    color: #c9d9e4;
    font-size: 14px;
    line-height: 1.5;
}
.site-codes {
    display: flex;
    flex-wrap: wrap;
    gap: 6px;
}
.site-codes button {
    color: var(--signal);
    background: color-mix(in srgb, var(--signal) 6%, transparent);
    border: 1px solid color-mix(in srgb, var(--signal) 32%, transparent);
    font: 600 14px var(--star-mono);
    min-width: 40px;
    min-height: 36px;
    padding: 4px;
}
.planet-legend .site-codes button[aria-current='true'] {
    color: #050d1b;
    background: var(--signal);
}
</style>
