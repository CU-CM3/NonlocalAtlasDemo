<script setup>
import { useId } from 'vue';

const { face, surface, arc, leaders, labels } = defineProps( {
    face: Object,
    surface: Array,
    arc: Object,
    leaders: Map,
    labels: Array,
} );
const shade = useId();
function at( marker ) {
    const { x, y } = leaders.get( marker ) || marker;
    return 'translate(' + 100 * x + ' ' + 100 * y + ')';
}
</script>

<template>
    <svg viewBox="-122 -122 244 244" fill="none" aria-hidden="true">
        <defs>
            <radialGradient :id="shade" cx="43%" cy="38%" r="66%">
                <stop stop-color="#91deff" stop-opacity=".15" />
                <stop offset=".74" stop-color="#031021" stop-opacity=".27" />
                <stop offset="1" stop-color="#010913" stop-opacity=".74" />
            </radialGradient>
        </defs>
        <circle r="100" :fill="surface[ 0 ]" />
        <path :d="face.land" :fill="surface[ 1 ]" opacity=".64" />
        <path :d="face.ice" :fill="surface[ 2 ]" opacity=".34" />
        <circle r="100" :fill="'url(#' + shade + ')'" stroke="#bfe9ff" stroke-opacity=".8" />
        <path :d="face.grid" stroke="#ceefff" stroke-width=".45" opacity=".32" />
        <path d="M-100 0h200M0 -100v200" stroke="#e4f6ff" stroke-opacity=".48" stroke-width=".55" />
        <circle r="103" stroke="#759ab7" stroke-opacity=".7" stroke-width=".4" />
        <g stroke="#9fc8e4" stroke-width=".52">
            <path
                v-for="i in 72"
                :key="i"
                :d="i % 6 ? 'M103 0h1.8' : 'M103 0h4.2'"
                :transform="'rotate(' + i * 5 + ')'"
            />
        </g>
        <g v-for="[ point, label ] in leaders" :key="point.key">
            <line
                :x1="100 * point.x"
                :y1="100 * point.y"
                :x2="100 * label.x"
                :y2="100 * label.y"
                :stroke="point.site.signal.color"
                stroke-width="1.4"
            />
            <circle
                :cx="100 * point.x"
                :cy="100 * point.y"
                r="3.2"
                stroke="#051527"
                stroke-width="1.5"
                :fill="point.site.signal.color"
            />
        </g>
        <g v-if="arc" data-chart-arc>
            <path :d="arc.path" stroke="#01101f" opacity=".87" stroke-width="4.3" />
            <path :d="arc.path" stroke="#c7f5ff" stroke-width="1.85" />
            <g v-if="arc.rim">
                <line
                    :x1="100 * arc.rim.x"
                    :y1="100 * arc.rim.y"
                    :x2="117 * arc.rim.x"
                    :y2="117 * arc.rim.y"
                    stroke="#c7f5ff"
                    stroke-width="1.6"
                />
                <circle
                    :cx="arc.rim.x * 117"
                    :cy="arc.rim.y * 117"
                    r="3.8"
                    stroke="#041224"
                    stroke-width="1.3"
                    fill="#fff"
                />
            </g>
        </g>
        <g
            v-for="marker in labels"
            :key="marker.key"
            :transform="at( marker )"
            :color="marker.site.signal.color"
            :data-plot="marker.key"
            :data-status="marker.site.status"
            :stroke="marker.selected ? '#ffffff' : 'currentColor'"
            :fill="marker.selected ? 'currentColor' : '#041424'"
            :stroke-width="marker.selected ? 1.25 : 0.7"
        >
            <title>
                {{ marker.key }} · {{ marker.site.textTitle }} · {{ marker.site.statusLabel }}
            </title>
            <circle v-if="marker.site.section === 'numerical'" r="10.4" />
            <rect v-else x="-10.5" y="-8.55" width="21" height="17.1" rx="3" />
            <text
                :fill="marker.selected ? '#041424' : 'currentColor'"
                stroke="none"
                text-anchor="middle"
                font-family="Menlo, Consolas, monospace"
                font-size="8.6"
                font-weight="bold"
                y="3.1"
            >
                {{ marker.key }}
            </text>
        </g>
    </svg>
</template>
