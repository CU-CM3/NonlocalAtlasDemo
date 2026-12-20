<script setup>
import { useId } from 'vue';

defineProps( { plots: Array } );
const beam = useId();
const shade = useId();
</script>

<template>
    <g v-if="plots.length">
        <defs>
            <radialGradient :id="beam">
                <stop offset="0" stop-color="black" />
                <stop offset=".62" stop-color="black" />
                <stop offset="1" stop-color="black" stop-opacity="0" />
            </radialGradient>
            <mask :id="shade" maskUnits="userSpaceOnUse" x="0" y="0" width="100%" height="100%">
                <rect width="100%" height="100%" fill="white" />
                <ellipse
                    v-for="p in plots"
                    :key="p.key"
                    :cx="p.x"
                    :cy="p.y"
                    :rx="Math.max( 18, p.r * 2.12 )"
                    :ry="Math.max( 20, p.r * 2.4 )"
                    :fill="'url(#' + beam + ')'"
                />
            </mask>
        </defs>
        <rect
            width="100%"
            height="100%"
            fill="#020b1a"
            opacity=".68"
            :mask="'url(#' + shade + ')'"
        />
    </g>
</template>
