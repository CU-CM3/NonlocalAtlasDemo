<script setup>
import { computed } from 'vue';

const { ruler, measure } = defineProps( { ruler: Object, measure: Object } );
defineEmits( [ 'chart' ] );
const marker = computed( () => ruler.marker );
const angle = computed( () => measure.pair.angle.toFixed( 1 ) + '°' );
const names = computed( () => measure.from.code + ' and ' + measure.to.code );
</script>

<template>
    <div class="globe-ruler" :data-measuring="measure.from.code + '/' + measure.to.code">
        <svg aria-hidden="true" fill="none" stroke-linecap="round" stroke-linejoin="round">
            <path :d="ruler.path" stroke="#031122" stroke-width="5" opacity=".87" />
            <path :d="ruler.path" stroke="#58d4fa" stroke-width="2.8" opacity=".8" />
            <path :d="ruler.path" stroke="#edffff" stroke-width="1" />
            <path :d="ruler.ticks" stroke="#00132a" stroke-width="3" />
            <path :d="ruler.ticks" stroke="#b8f5ff" stroke-width="1.3" />
            <path :d="ruler.major" stroke="#00132a" stroke-width="4" />
            <path :d="ruler.major" stroke="#e2fcff" stroke-width="2" />
            <template v-if="marker?.leader">
                <path
                    :d="
                        'M' +
                        marker.x +
                        ',' +
                        marker.y +
                        'L' +
                        ruler.center.x +
                        ',' +
                        ruler.center.y
                    "
                    stroke="#b0f4ff"
                    stroke-width="1.5"
                    stroke-dasharray="2 3"
                />
                <circle
                    :cx="ruler.center.x"
                    :cy="ruler.center.y"
                    r="4"
                    stroke="#021927"
                    stroke-width="2"
                    fill="#c5f9ff"
                />
            </template>
        </svg>
        <button
            v-if="marker"
            type="button"
            aria-haspopup="dialog"
            data-angle
            :aria-label="'Angle between ' + names + ' · ' + angle + ' · Open distance chart'"
            title="Open distance chart"
            :class="{ small: marker.w < 70 }"
            :style="{
                left: marker.x + 'px',
                top: marker.y + 'px',
                width: marker.w + 'px',
                height: marker.h + 'px',
            }"
            @click="$emit( 'chart' )"
        >
            {{ angle }}
        </button>
    </div>
</template>

<style scoped>
.globe-ruler,
svg {
    position: absolute;
    inset: 0;
    width: 100%;
    height: 100%;
    pointer-events: none;
}
.globe-ruler {
    opacity: var(--arrival, 1);
    z-index: 2;
}
svg {
    filter: drop-shadow(0 1px 2px #001529e0);
}
.globe-ruler button {
    position: absolute;
    transform: translate(-50%, -50%);
    background: linear-gradient(#123247, #071a2c);
    color: #c8f7ff;
    border: 1px solid #90eaff;
    box-shadow:
        0 2px 14px #02111fcc,
        0 0 6px #5ddcff40;
    padding: 0;
    border-radius: 5px;
    pointer-events: auto;
    font: 600 15px/1 var(--star-mono);
    white-space: nowrap;
}
.globe-ruler button.small {
    font-size: 13px;
}
.globe-ruler button:hover {
    background: #c1efff;
    color: #052032;
}
</style>
