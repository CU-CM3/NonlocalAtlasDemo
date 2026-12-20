<script setup>
defineProps( { arrows: Array, active: String, tooltip: String } );
const emit = defineEmits( [ 'read', 'focus', 'leave' ] );
function text( { from, to } ) {
    return from.code + ' mentions ' + to.code + ' · Read passage';
}
function related( active, { key, mention } ) {
    return active === key || active === mention.from.code || active === mention.to.code;
}
</script>

<template>
    <div class="globe-passages" role="group" aria-label="Text mentions in view">
        <svg
            class="links"
            aria-hidden="true"
            fill="none"
            stroke-linecap="round"
            stroke-linejoin="round"
        >
            <g
                v-for="arrow in arrows"
                :key="arrow.key"
                :class="{ picked: related( active, arrow ) }"
                :data-passage-line="arrow.mention.id"
            >
                <path :d="arrow.path" stroke="#090e19" stroke-width="5" opacity=".85" />
                <path :d="arrow.path" stroke="#ff9c30" stroke-width="3.3" opacity=".72" />
                <path :d="arrow.path" stroke="#ffe4a7" stroke-width="1.65" />
                <path
                    class="motion"
                    :d="arrow.path"
                    stroke="#fff"
                    stroke-width="2.5"
                    pathLength="100"
                />
                <circle
                    :cx="arrow.first.x"
                    :cy="arrow.first.y"
                    :r="arrow.size * 0.13"
                    stroke="#071524"
                    stroke-width="1.25"
                    fill="#ffe7b5"
                />
                <path
                    class="stroke"
                    :data-map-key="arrow.key"
                    :d="arrow.path"
                    stroke="transparent"
                    stroke-width="10"
                    @pointerleave="emit( 'leave', $event )"
                    @click="emit( 'read', arrow.mention )"
                />
            </g>
        </svg>
        <button
            v-for="arrow in arrows"
            :key="arrow.key"
            type="button"
            :aria-describedby="active === arrow.key ? tooltip : undefined"
            :aria-label="text( arrow.mention )"
            :data-map-key="arrow.key"
            :data-orbit-mention="arrow.mention.id"
            :class="{ picked: related( active, arrow ) }"
            :style="{ left: arrow.marker.x + 'px', top: arrow.marker.y + 'px' }"
            @pointerleave="emit( 'leave', $event )"
            @focus="emit( 'focus', arrow.key )"
            @blur="emit( 'focus', '' )"
            @click="emit( 'read', arrow.mention )"
        >
            <svg
                viewBox="-12 -12 24 24"
                aria-hidden="true"
                :width="arrow.size"
                :height="arrow.size"
                :style="{ transform: 'rotate(' + arrow.angle + 'rad)' }"
            >
                <circle r="9.7" stroke="#151627" stroke-width="2.8" fill="#302517" />
                <circle r="9.4" stroke="#ffd388" stroke-width="1.4" fill="#302517" />
                <path d="M-5 -5.5 6.8 0 -5 5.5 -2.5 0 Z" fill="#fff0c2" />
            </svg>
        </button>
    </div>
</template>

<style scoped>
.globe-passages,
.links {
    position: absolute;
    inset: 0;
    width: 100%;
    height: 100%;
    pointer-events: none;
    z-index: 2;
}
.globe-passages {
    opacity: var(--arrival, 1);
}
.links {
    z-index: auto;
}
.stroke {
    cursor: pointer;
    pointer-events: stroke;
}
.globe-passages button {
    position: absolute;
    display: grid;
    place-items: center;
    padding: 0;
    transform: translate(-50%, -50%);
    border: 0;
    border-radius: 50%;
    background: none;
    width: 26px;
    height: 26px;
    pointer-events: auto;
    touch-action: none;
}
.globe-passages button svg {
    pointer-events: none;
    filter: drop-shadow(0 0 4px #ffad3180);
}
.picked,
.globe-passages button:hover {
    filter: drop-shadow(0 0 6px #ffb12d);
}
.picked circle:last-of-type {
    fill: #ffe9ac;
    stroke: #fffbe8;
}
.picked svg path {
    fill: #311704;
}
.motion {
    display: none;
}
@media (prefers-reduced-motion: no-preference) {
    .picked .motion {
        display: block;
        pointer-events: none;
        stroke-dasharray: 8 112;
        animation: move 1.35s linear 2 both;
    }
    @keyframes move {
        from {
            stroke-dashoffset: 9;
        }
        to {
            stroke-dashoffset: -102;
        }
    }
}
</style>
