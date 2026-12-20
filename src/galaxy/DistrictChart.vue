<script setup>
import { computed, useId } from 'vue';
import { districtChart, districtContours } from './coast.js';
import { platformEdge } from './districts.js';
import { project } from './layout.js';

const { layout, pose, plots, detailed } = defineProps( {
    layout: Object,
    pose: Object,
    plots: Array,
    detailed: Boolean,
} );
const depth = useId();
const steel = useId();
const tones = computed( () => layout.landed.planet.surface );
const coast = computed( () => detailed && districtChart( layout ) );
const bands = computed( () => ( coast.value ? districtContours( coast.value, layout, pose ) : [] ) );
const walkways = computed( () => {
    const { unit, walkways } = layout.landed;
    return walkways
        .map( ( { x, z, width, length, across } ) => {
            const u = ( across ? length : width ) / 2,
                v = ( across ? width : length ) / 2;
            const points = [
                [ -u, -v ],
                [ u, -v ],
                [ u, v ],
                [ -u, v ],
            ].map( ( [ dx, dz ] ) => {
                const p = project( [ ( x + dx ) * unit, -0.015 * unit, ( z + dz ) * unit ], layout, pose );
                return p.x.toFixed( 2 ) + ',' + p.y.toFixed( 2 );
            } );
            return 'M' + points.join( ' ' ) + 'Z';
        } )
        .join( '' );
} );
const decks = new Map(
    [ 'theory', 'numerical' ].map( ( section ) => [
        section,
        { outer: platformEdge( 0, section ), inner: platformEdge( 0.18, section ) },
    ] ),
);
function path( plot, key, height ) {
    const [ a, , b ] = plot.position;
    const s = plot.size;
    const points = decks.get( plot.site.section )[ key ];
    return points
        .map( ( [ u, v ] ) => {
            const p = project( [ a + u * s, height * s, b - v * s ], layout, pose );
            return p.x.toFixed( 2 ) + ',' + p.y.toFixed( 2 );
        } )
        .join( ' ' );
}
</script>

<template>
    <g>
        <defs>
            <radialGradient :id="depth" r="68%" fx="36%" fy="39%">
                <stop offset="0" stop-color="#c4eaff" stop-opacity=".12" />
                <stop offset=".44" stop-color="#081931" stop-opacity=".15" />
                <stop offset="1" stop-color="#000b16" stop-opacity=".62" />
            </radialGradient>
            <linearGradient :id="steel" x2=".32" y2="1">
                <stop stop-color="#334c63" />
                <stop offset="1" stop-color="#0e1b2c" />
            </linearGradient>
        </defs>
        <rect width="100%" height="100%" :fill="tones[ 0 ]" />
        <path
            v-for="( d, i ) of bands"
            :key="i"
            :d="d"
            :fill="tones[ i === 1 ? 1 : 2 ]"
            :opacity="[ 0.23, 0.68, 0.21, 0.25 ][ i ]"
        />
        <rect width="100%" height="100%" :fill="'url(#' + depth + ')'" />
        <path v-if="walkways" :d="walkways" fill="#304559" stroke="#8095aa" />
        <g
            v-for="plot in plots"
            :key="plot.key"
            :color="plot.site.signal.color"
            :data-platform="plot.key"
        >
            <polygon :points="path( plot, 'outer', -0.27 )" fill="#05101e" />
            <polygon
                :points="path( plot, 'outer', 0 )"
                :fill="'url(#' + steel + ')'"
                stroke="#59768f"
                :stroke-width="Math.max( 1, plot.r * 0.047 )"
            />
            <polygon
                :points="path( plot, 'inner', 0 )"
                fill="none"
                opacity=".53"
                stroke="currentColor"
                :stroke-width="Math.max( 1, plot.r * 0.027 )"
            />
        </g>
    </g>
</template>
