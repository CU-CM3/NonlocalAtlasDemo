<script setup>
import { computed, useId } from 'vue';
import { orbitPoint, project } from './layout.js';
import { horizon, projectChart, projectedRing, reliefChart } from './chart.js';
import { ringVisibility } from './worlds.js';
import BuildingIcon from './BuildingIcon.vue';
import DistrictChart from './DistrictChart.vue';

// A comparison shows two projections if WebGL is unavailable.
const daylight = useId();
const halo = useId();

const { layout, pose, points, sites, detailed, lights } = defineProps( {
    layout: Object,
    pose: Object,
    points: Array,
    sites: Array,
    lights: Map,
    detailed: Boolean,
} );
const orbits = computed( () =>
    layout.orbits.map( ( orbit ) => ( {
        color: orbit.color,
        points: Array.from( { length: 80 }, ( _, i ) => {
            const p = project( orbitPoint( orbit, ( i * Math.PI ) / 40 ), layout, pose );
            return p.x + ',' + p.y;
        } ).join( ' ' ),
    } ) ),
);
const surface = computed( () => layout.level === 'surface' && !layout.landed );
const fraction = computed( () => ( surface.value ? horizon( layout ) : 0 ) );
const radius = computed( () => 1 / Math.sqrt( 1 - fraction.value ** 2 ) );
const seed = computed( () => ( surface.value && detailed ? layout.bodies[ 0 ].seed : null ) );
const chart = computed( () => ( seed.value == null ? null : reliefChart( seed.value ) ) );
const relief = computed( () =>
    chart.value ? projectChart( chart.value, fraction.value, pose.yaw, pose.pitch ) : null,
);
const opacity = computed( () => ringVisibility( layout, pose ) );
const objects = computed( () =>
    points
        .filter( ( p ) => !p.inactive )
        .sort( ( a, b ) => a.layer - b.layer )
        .map( ( p ) => ( {
            ...p,
            belt: p.ring && opacity.value ? projectedRing( p, layout, pose ) : [],
        } ) ),
);
const buildings = computed( () => [ ...sites ].sort( ( a, b ) => a.z - b.z ) );
</script>

<template>
    <svg aria-hidden="true" class="projected-map">
        <defs>
            <radialGradient :id="daylight" cx="50%" cy="50%" r="50%" fx="24%" fy="26%">
                <stop offset="0" stop-color="#f1faff" stop-opacity=".43" />
                <stop offset=".39" stop-color="#103558" stop-opacity=".18" />
                <stop offset=".82" stop-color="#030f22" stop-opacity=".82" />
                <stop offset=".97" stop-color="#09192d" stop-opacity=".9" />
                <stop offset="1" stop-color="#a9e3ff" stop-opacity=".73" />
            </radialGradient>
            <radialGradient :id="halo">
                <stop offset="0" stop-color="#fff" />
                <stop offset=".25" stop-color="#ffe6c6" stop-opacity=".77" />
                <stop offset=".55" stop-color="currentColor" stop-opacity=".42" />
                <stop offset="1" stop-color="currentColor" stop-opacity="0" />
            </radialGradient>
        </defs>
        <DistrictChart
            v-if="layout.landed"
            :layout="layout"
            :pose="pose"
            :plots="buildings"
            :detailed="detailed"
        />
        <polygon
            v-for="( orbit, i ) in orbits"
            :key="i"
            :points="orbit.points"
            :stroke="orbit.color"
            :opacity="0.29 * ( pose.orbitGain ?? 1 )"
            fill="none"
        />
        <g
            v-for="body in objects"
            :key="body.key"
            :color="body.color"
            :transform="`translate(${body.x} ${body.y}) scale(${body.r})`"
        >
            <template v-if="body.system">
                <circle r="5" :fill="'url(#' + halo + ')'" />
                <ellipse v-if="!layout.bridge" rx="9" ry=".2" :fill="'url(#' + halo + ')'" />
                <circle r="1" fill="#fffbe8" />
            </template>
            <template v-else>
                <path
                    v-for="band in body.belt"
                    :key="'far' + band.width"
                    :d="band.far"
                    :stroke-width="band.width"
                    :opacity="opacity * band.opacity"
                    stroke="#ecdfc9"
                    fill="none"
                />
                <g :transform="`scale(${radius})`">
                    <circle r="1" :fill="body.planet.surface[ surface ? 0 : 1 ]" />
                    <g v-if="relief" transform="scale(.00390625)">
                        <path :d="relief.land" :fill="body.planet.surface[ 1 ]" opacity=".66" />
                        <path :d="relief.ice" :fill="body.planet.surface[ 2 ]" opacity=".44" />
                        <path
                            :d="relief.grid"
                            :stroke="body.planet.surface[ 2 ]"
                            opacity=".33"
                            fill="none"
                            stroke-width=".63"
                        />
                    </g>
                    <circle r="1" :fill="'url(#' + daylight + ')'" />
                </g>
                <path
                    v-for="band in body.belt"
                    :key="'near' + band.width"
                    :d="band.near"
                    :stroke-width="band.width"
                    :opacity="opacity * band.opacity"
                    stroke="#ecdfc9"
                    fill="none"
                />
            </template>
        </g>
        <g
            v-for="pin in buildings"
            :key="pin.key"
            :color="pin.site.signal.color"
            :transform="`translate(${pin.x} ${pin.y}) scale(${pin.r / 21})`"
        >
            <ellipse cy="15" rx="25" ry="9.5" fill="#020b19" opacity=".63" />
            <ellipse
                v-if="lights?.has( pin.key )"
                cy="13"
                rx="26"
                ry="11"
                fill="none"
                stroke="currentColor"
                stroke-width="1.85"
                pathLength="8"
                stroke-dasharray=".78 .22"
                :opacity="lights.get( pin.key )"
            />
            <BuildingIcon
                :section="pin.site.section"
                :design="pin.site.building.design"
                :theorem="pin.site.building.shape === 'tower'"
                x="-28"
                y="-21"
                width="56"
                height="44"
                :stroke-width="pin.r < 14 ? 2 : 1.3"
            />
        </g>
    </svg>
</template>
