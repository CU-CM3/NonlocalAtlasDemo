<script setup>
import { computed } from 'vue';
import { rotate } from './layout.js';
import { hemispherePoint } from './geography.js';
import { hemisphereArc } from './hemispheres.js';

const { sites, pose, first, second } = defineProps( {
    sites: Array,
    pose: Object,
    first: Object,
    second: Object,
} );

// Keep the same north and horizon as the main view at every zoom level.
// Show only the two relevant foundations in this small space.
const plots = computed( () =>
    [ first, second ].map( ( site ) => {
        const normal = rotate( sites.find( ( item ) => item.site === site ).normal, pose );
        return { site, normal, ...hemispherePoint( normal ) };
    } ),
);
const path = computed( () => hemisphereArc( ...plots.value ) );
</script>

<template>
    <svg viewBox="0 0 108 68" class="locator" aria-hidden="true" fill="none">
        <g
            v-for="side of [ 1, -1 ]"
            :key="side"
            :transform="'translate(' + ( side > 0 ? 26 : 82 ) + ' 26)'"
        >
            <g stroke="#648da6" stroke-width=".7">
                <circle r="21" fill="#071525" />
                <path d="M0 -21V21M-21 0H21" />
                <ellipse rx="10.5" ry="21" />
            </g>
            <path
                v-if="path.has( side )"
                :d="path.get( side ).path"
                transform="scale(.21)"
                stroke="#fff"
                stroke-width="7"
                stroke-dasharray="9 10"
                stroke-linecap="round"
            />
            <template v-for="plot in plots" :key="plot.site.code">
                <g
                    v-if="plot.side === side"
                    :data-locator-site="plot.site.code"
                    :transform="'translate(' + 21 * plot.x + ' ' + 21 * plot.y + ')'"
                    :fill="plot.site.signal.color"
                >
                    <circle
                        r="5.1"
                        stroke="white"
                        fill="#091729"
                        :stroke-dasharray="plot.site === first ? undefined : '2 2'"
                    />
                    <circle v-if="plot.site.section === 'numerical'" r="3.3" />
                    <path v-else d="M-2.9 -2.9h5.8v5.8h-5.8Z" />
                </g>
            </template>
            <text y="38" text-anchor="middle" fill="currentColor" font-size="12">
                {{ side > 0 ? 'Near' : 'Far' }}
            </text>
        </g>
    </svg>
</template>

<style scoped>
.locator {
    width: 100px;
    height: 63px;
    float: right;
    margin-left: 8px;
    margin-bottom: 3px;
    color: var(--star-muted);
}
</style>
