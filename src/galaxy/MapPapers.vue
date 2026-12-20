<script setup>
import { computed } from 'vue';
import { relationTypes } from '../paper-relations.js';
import { countLabel, lanes } from './atlas.js';
import { comparePath, planetPath, routePath } from './location.js';
import MapIcon from './MapIcon.vue';
import PlanetPortrait from './PlanetPortrait.vue';
import { buildingCounts } from './planetSizes.js';

const { atlas, selection, links, locatable, active } = defineProps( {
    atlas: Object,
    selection: Array,
    links: Array,
    locatable: Boolean,
    active: String,
} );
const emit = defineEmits( [ 'choose', 'locate', 'visit', 'preview' ] );
const rows = computed( () =>
    selection.map( ( id ) => {
        const planet = atlas.planets.get( id );
        const planets = atlas.areas.get( planet.system ).planets;
        return {
            planet,
            id,
            planets,
            year: planet.paper.year,
            orbit: planets.indexOf( planet ) + 1,
            ...buildingCounts( planet ),
        };
    } ),
);
const sameArea = computed( () => rows.value[ 0 ].planet.system === rows.value[ 1 ]?.planet.system );
const difference = computed( () => {
    if ( rows.value.length !== 2 ) return '';
    const diff = Math.abs( rows.value[ 0 ].year - rows.value[ 1 ].year );
    return diff ? countLabel( diff, 'year' ) + ' apart' : 'Same year';
} );
</script>

<template>
    <div class="map-papers">
        <div class="paper-picks">
            <label v-for="( title, i ) in [ 'Focus paper', 'Compare with' ]" :key="title">
                <span>{{ title }}</span>
                <span class="selection" aria-hidden="true">
                    <template v-if="rows[ i ]">{{ rows[ i ].id }} · {{ rows[ i ].year }}</template>
                    <template v-else>None</template>
                    <MapIcon name="collapse" />
                </span>
                <select
                    :aria-label="title"
                    :value="selection[ i ] || ''"
                    :data-map-control="'paper-' + i"
                    :disabled="i === 1 && atlas.planets.size < 2"
                    @change="emit( 'choose', i, $event.target.value )"
                >
                    <option v-if="i === 1" value="">None</option>
                    <optgroup v-for="area in atlas.systems" :key="area.name" :label="area.name">
                        <option
                            v-for="planet in area.planets"
                            :key="planet.id"
                            :value="planet.id"
                            :disabled="i === 1 && selection[ 0 ] === planet.id"
                        >
                            {{ planet.id }} · {{ planet.name }} · {{ planet.paper.year }}
                        </option>
                    </optgroup>
                </select>
            </label>
        </div>
        <h3 v-if="difference">
            {{ sameArea ? 'Same research area' : 'Two research areas' }}
            <span>{{ difference }}</span>
        </h3>
        <h3 v-else>Paper position</h3>
        <button
            v-for="( item, i ) in rows"
            :key="item.id"
            class="map-card"
            :data-map-control="'open-' + item.id"
            :style="{
                '--area': item.planet.color,
                '--mark': i ? 'var(--companion)' : 'var(--primary)',
            }"
            :aria-label="
                'Open planet ' +
                item.id +
                ' · ' +
                item.planet.paper.title +
                ' · ' +
                countLabel( item.total, 'result' ) +
                ' · Theory ' +
                item.theory +
                ' · Numerical ' +
                item.numerical
            "
            :title="item.planet.paper.title"
            type="button"
            @click="emit( 'visit', planetPath( item.planet ) )"
        >
            <PlanetPortrait :planet="item.planet" />
            <span class="identity">
                <b>{{ item.id }}</b>
                {{ item.planet.name }}
                <MapIcon name="next" />
            </span>
            <span class="area">{{ item.planet.system }}</span>
            <span class="row">
                <strong>{{ item.year }}</strong>
                <span class="scale" aria-hidden="true">
                    <i
                        v-for="orbit in item.planets"
                        :key="orbit.id"
                        :class="{ here: orbit.id === item.id }"
                    ></i>
                </span>
                Orbit {{ item.orbit }} of {{ item.planets.length }}
            </span>
            <span class="result-counts">
                {{ countLabel( item.total, 'result' ) }} · Theory {{ item.theory }} · Numerical
                {{ item.numerical }}
            </span>
        </button>
        <button
            v-if="selection.length === 2"
            type="button"
            class="action secondary map-compare"
            data-map-control="compare"
            @click="emit( 'visit', comparePath( ...selection ) )"
        >
            <MapIcon name="compare" />
            Compare surfaces
        </button>
        <template v-if="selection.length === 2">
            <h3>
                Direct links
                <span>{{ links.length }}</span>
            </h3>
            <button
                v-for="link in links"
                :key="link.id"
                type="button"
                class="map-record"
                :style="{ '--lane': lanes[ link.type ].color }"
                :data-map-control="'link-' + link.id"
                :data-map-link="link.id"
                :class="{ active: active === link.id }"
                @pointerenter="emit( 'preview', link.id )"
                @pointerleave="emit( 'preview', '' )"
                @focus="emit( 'preview', link.id )"
                @blur="emit( 'preview', '' )"
                @click="emit( 'visit', routePath( link ) )"
            >
                <span>
                    {{ link.from }} {{ relationTypes[ link.type ].directed ? '→' : '—' }}
                    {{ link.to }}
                </span>
                {{ relationTypes[ link.type ].label }}
                <MapIcon name="open" />
            </button>
            <p v-if="!links.length" class="subtle">
                The Atlas records no direct link between these papers.
            </p>
        </template>
        <template v-if="locatable">
            <h3>Locate {{ selection[ 0 ] }} in Paper Atlas</h3>
            <div class="paper-picks">
                <button
                    v-for="space in [ false, true ]"
                    :key="String( space )"
                    type="button"
                    :data-map-control="space ? 'locate-3D' : 'locate-2D'"
                    :data-locate="space ? '3D' : '2D'"
                    class="action secondary"
                    @click="emit( 'locate', space )"
                >
                    {{ space ? 'Open 3D' : 'Open 2D' }}
                    <MapIcon name="open" />
                </button>
            </div>
            <p class="subtle">Select Galaxy to return to this comparison.</p>
        </template>
        <p class="subtle">
            Each star represents a research area. The orbits follow publication order within that
            area. Paper IDs break ties. Distance does not measure similarity.
        </p>
    </div>
</template>

<style scoped>
.map-papers {
    container-type: inline-size;
    padding: 16px clamp(14px, 1.5vw, 28px) max(20px, env(safe-area-inset-bottom));
}
.paper-picks {
    display: grid;
    grid-template-columns: repeat(2, minmax(0, 1fr));
    gap: 10px;
}
.paper-picks label {
    position: relative;
    font-size: 13px;
    font-weight: 600;
    color: var(--primary);
}
.paper-picks label + label {
    color: var(--companion);
}
.paper-picks select {
    position: absolute;
    inset: auto 0 0;
    width: 100%;
    min-width: 0;
    height: 40px;
    font-size: 16px;
    opacity: 0;
    cursor: pointer;
}
.paper-picks label:has(select:focus-visible) .selection {
    outline: 2px solid var(--focus);
    outline-offset: 2px;
}
.paper-picks label:has(select:disabled) .selection {
    opacity: 0.65;
}
.selection {
    display: flex;
    align-items: center;
    justify-content: space-between;
    height: 40px;
    font: 600 14px var(--star-mono);
    color: var(--star-ink);
    margin-top: 6px;
    background-color: #102438;
    border: 1px solid var(--star-edge);
    padding-inline: 10px;
    border-radius: 5px;
    white-space: nowrap;
}
h3,
.row,
.identity,
.map-record {
    display: flex;
    align-items: center;
}
h3 {
    justify-content: space-between;
    gap: 8px;
    color: var(--star-ink);
    margin: 18px 0 9px;
    font-size: 14px;
}
h3 span {
    color: var(--star-muted);
    font: 500 12px var(--star-mono);
}
.map-card,
.map-record {
    padding: 10px 12px;
    text-align: left;
    width: 100%;
    font-size: 13px;
    border: 1px solid var(--star-edge);
    background: #0f2134a6;
    color: var(--star-ink);
    border-radius: 6px;
}
.map-card {
    display: block;
    margin-bottom: 8px;
}
.map-card .planet-portrait {
    float: left;
    --space: 40px;
    --unit: 25px;
    margin: 0 10px 0 -4px;
}
.identity {
    font-weight: 600;
    font-size: 14px;
    gap: 8px;
}
.identity b {
    color: var(--mark);
    font-family: var(--star-mono);
}
.map-papers .map-icon {
    width: 16px;
    height: 16px;
}
.identity .map-icon,
.map-record .map-icon {
    margin-left: auto;
    color: var(--star-muted);
}
.area {
    display: block;
    margin-top: 1px;
    color: var(--area);
}
.row {
    clear: both;
    font: 500 12px/1.4 var(--star-mono);
    margin: 10px 0 4px;
    gap: 10px;
}
.scale {
    display: flex;
    align-items: center;
    gap: 3px;
    flex: 1;
}
.scale i {
    flex: 1 0 3px;
    background: #536779;
    height: 5px;
    border-radius: 2px;
}
.scale i.here {
    height: 10px;
    background: var(--area);
    box-shadow: 0 0 6px var(--area);
}
.result-counts {
    color: var(--star-muted);
    font-size: 12px;
}
.map-compare {
    width: 100%;
}
.map-record {
    gap: 12px;
    margin: 5px 0;
    min-height: 42px;
}
.map-record span {
    color: var(--lane);
    font: 600 13px/1.4 var(--star-mono);
    min-width: 5.5em;
}
.map-record.active {
    border-color: var(--lane);
}
p {
    margin: 12px 0 0;
}
@container (max-width: 266px) {
    .selection {
        padding-inline: 5px;
        font-size: 12px;
    }
    .map-papers .selection .map-icon {
        width: 13px;
    }
    h3 {
        align-items: flex-start;
        flex-direction: column;
        gap: 2px;
    }
    .row {
        gap: 5px;
        font-size: 11px;
    }
    .scale {
        gap: 2px;
    }
}
@container (max-width: 215px) {
    .selection {
        font-size: 11px;
        padding-inline: 3px;
    }
    .paper-picks label,
    .map-record {
        font-size: 12px;
    }
    .scale {
        display: none;
    }
    .row {
        justify-content: space-between;
    }
}
@media (max-width: 550px), (max-height: 520px) {
    .map-papers {
        padding-top: 10px;
    }
    h3 {
        margin-top: 10px;
        font-size: 13px;
    }
    .map-card {
        padding: 8px;
    }
    .map-record {
        padding-inline: 8px;
        gap: 7px;
    }
    .row {
        margin-block: 5px 1px;
    }
}
</style>
