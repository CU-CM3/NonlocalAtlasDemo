<script setup>
import PlanetPortrait from './PlanetPortrait.vue';
import { countLabel } from './atlas.js';
import { moveInGrid } from './gridKeys.js';

const { rows, sort } = defineProps( { rows: Array, sort: String } );
const emit = defineEmits( [ 'choose', 'sort' ] );

function summary( row ) {
    const { planet, theory, numerical, total, results, openResult } = row;
    const text = [
        planet.id,
        planet.paper.title,
        planet.system,
        countLabel( total, 'result' ),
        'Theory ' + theory,
        'Numerical ' + numerical,
    ];
    if ( openResult )
        text.push(
            results.length === 1
                ? 'Open ' + results[ 0 ].code
                : countLabel( results.length, 'matching result' ),
        );
    return text.join( ' · ' );
}
</script>

<template>
    <div class="size-chart">
        <div class="size-key">
            <span>Planet size shows the total number of results.</span>
            <span class="kinds">
                <i></i>
                Theory
                <i class="round"></i>
                Experiments and methods
            </span>
            <label>
                Sort by
                <select
                    :value="sort"
                    aria-label="Sort planets by"
                    @change="emit( 'sort', $event.target.value )"
                >
                    <option value="total">Planet size</option>
                    <option value="theory">Theory</option>
                    <option value="numerical">Numerical</option>
                </select>
            </label>
        </div>
        <ul class="size-planets" aria-label="Planet sizes" @keydown="moveInGrid">
            <li v-for="row in rows" :key="row.planet.id">
                <button
                    type="button"
                    :data-size-planet="row.planet.id"
                    :style="{ '--area': row.planet.color }"
                    :aria-label="summary( row )"
                    :title="summary( row )"
                    @click="emit( 'choose', row )"
                >
                    <span class="name">
                        <b>{{ row.planet.id }}</b>
                        <span>{{ row.total }}</span>
                    </span>
                    <PlanetPortrait :planet="row.planet" />
                    <span class="subject">{{ row.planet.name }}</span>
                    <span class="kinds">
                        <i></i>
                        {{ row.theory }}
                        <i class="round"></i>
                        {{ row.numerical }}
                    </span>
                    <span class="matching" v-if="row.openResult">
                        {{
                            row.results.length === 1
                                ? 'Open ' + row.results[ 0 ].code
                                : row.results.length + ' matches'
                        }}
                    </span>
                </button>
            </li>
        </ul>
    </div>
</template>

<style scoped>
.size-chart {
    container-type: inline-size;
}
.size-key,
.kinds,
.size-key label {
    display: flex;
    align-items: center;
    gap: 6px;
}
.size-key {
    font-size: 14px;
    line-height: 1.5;
    gap: 7px 22px;
    flex-wrap: wrap;
    margin: 0 0 12px;
}
.kinds {
    color: var(--star-muted);
}
.kinds i {
    border: 1.5px solid currentColor;
    width: 9px;
    height: 9px;
    flex: none;
}
.kinds .round {
    border-radius: 50%;
    margin-inline-start: 9px;
}
.size-key label {
    margin-inline-start: auto;
    color: var(--star-muted);
    font-size: 13px;
}
.size-key select {
    color: var(--star-ink);
    border: 1px solid var(--star-edge);
    border-radius: 6px;
    padding: 6px 8px;
    background-color: #102438;
    font-size: 14px;
}
.size-planets {
    display: grid;
    grid-template-columns: repeat(auto-fill, minmax(108px, 1fr));
    list-style: none;
    padding: 0;
    margin: 0;
    gap: 7px;
}
.size-planets button {
    display: flex;
    flex-direction: column;
    align-items: center;
    justify-content: flex-start;
    width: 100%;
    height: 100%;
    gap: 2px;
    border-radius: 6px;
    border: 1px solid var(--star-edge);
    background: linear-gradient(#0e253d, #0a1c30);
    text-align: center;
    padding: 7px 6px 8px;
    line-height: 1.35;
    scroll-margin: 4px;
}
.size-planets button:is(:hover, :focus-visible) {
    border-color: var(--area);
    background: #14324c;
}
.name {
    display: flex;
    justify-content: space-between;
    width: 100%;
    padding: 0 4px;
    color: var(--star-ink);
    font: 600 14px/1.3 var(--star-mono);
}
.name b {
    color: var(--area);
}
.planet-portrait {
    --space: 65px;
    --unit: 42px;
}
.subject {
    color: var(--star-ink);
    font-size: 13px;
    line-height: 1.3;
    overflow-wrap: anywhere;
    margin-bottom: 3px;
    text-wrap: balance;
}
.size-planets .kinds {
    font: 13px/1.5 var(--star-mono);
    margin-top: auto;
}
.matching {
    font-size: 12px;
    font-weight: 600;
    color: var(--star-accent);
}
@container (min-width: 1090px) {
    .size-planets {
        grid-template-columns: repeat(10, minmax(0, 1fr));
    }
    @media (max-height: 880px) {
        .planet-portrait {
            --unit: clamp(29px, calc(15dvh - 85px), 42px);
            --space: calc(var(--unit) * 1.5);
        }
        .size-planets button {
            padding: 4px;
            gap: 1px;
        }
        .name {
            font-size: 13px;
        }
        .subject {
            font-size: 12px;
            margin-bottom: 0;
        }
        .size-planets .kinds {
            line-height: 1.3;
        }
    }
}
@container (max-width: 760px) {
    .size-key {
        font-size: 13px;
    }
    .size-planets {
        grid-template-columns: repeat(auto-fill, minmax(100px, 1fr));
    }
    .planet-portrait {
        --space: 54px;
        --unit: 36px;
    }
}
@container (max-width: 452px) {
    .size-key label {
        margin-inline-start: 0;
    }
    .size-planets {
        gap: 6px;
    }
    .size-planets button {
        padding: 6px 4px;
    }
    .subject {
        font-size: 12px;
    }
    .size-key {
        gap: 5px 10px;
    }
}
</style>
