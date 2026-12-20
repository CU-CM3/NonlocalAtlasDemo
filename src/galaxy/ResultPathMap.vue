<script setup>
import { planetPath, recordHref } from './location.js';

const { diagram, active } = defineProps( { diagram: Object, active: String } );
const emit = defineEmits( [ 'visit', 'point', 'leave', 'focus' ] );

function matches( line ) {
    return [
        line.key,
        line.a.key,
        line.b.key,
        'p-' + line.a.planet.id,
        'p-' + line.b.planet.id,
    ].includes( active );
}
function indicator( line ) {
    return (
        'translate(' +
        line.center.x +
        ' ' +
        line.center.y +
        ') rotate(' +
        line.angle +
        ') scale(' +
        line.scale +
        ')'
    );
}
</script>

<template>
    <svg aria-hidden="true" class="result-lines" fill="none" stroke-linecap="round">
        <g v-for="line in diagram.lines" :key="line.key" :class="{ dim: active && !matches( line ) }">
            <path :d="line.path" stroke="#040e1dc9" stroke-width="6" />
            <path
                :d="line.path"
                :stroke="line.color"
                :stroke-dasharray="line.dash || null"
                :stroke-width="matches( line ) ? 3.4 : 2.2"
            />
            <g :transform="indicator( line )" stroke="#071524" stroke-width="2" :fill="line.color">
                <path v-if="line.record.mention" d="M-7 -7 9 0-7 7-3 0Z" stroke-linejoin="round" />
                <circle v-else r="5" />
            </g>
            <path
                :d="line.path"
                class="path-lane"
                :data-path-lane="line.key"
                :data-map-key="line.key"
                stroke="transparent"
                stroke-width="11"
                @pointerleave="emit( 'leave', $event )"
                @click="emit( 'visit', recordHref( line.record ) )"
            />
        </g>
        <!-- Keep the center of each record above all the wider strokes. -->
        <circle
            v-for="line in diagram.lines"
            :key="'anchor-' + line.key"
            class="path-anchor"
            :data-path-anchor="line.key"
            :data-map-key="line.key"
            :cx="line.center.x"
            :cy="line.center.y"
            r="5"
            @pointerleave="emit( 'leave', $event )"
            @click="emit( 'visit', recordHref( line.record ) )"
        />
    </svg>
    <button
        v-for="box in diagram.titles"
        :key="box.body.key"
        type="button"
        class="path-world"
        :class="{ compact: box.compact, active: active === box.body.key }"
        :data-planet="box.body.planet.id"
        :data-map-key="box.body.key"
        :aria-label="'Open ' + box.body.planet.id + ' · ' + box.body.planet.paper.title"
        :style="{
            left: box.x + 'px',
            top: box.y + 'px',
            width: box.w + 'px',
            height: box.h + 'px',
            '--tint': box.body.color,
        }"
        @pointerleave="emit( 'point', '' )"
        @focus="emit( 'focus', box.body.key )"
        @blur="emit( 'focus', '' )"
        @click="emit( 'visit', planetPath( box.body.planet ) )"
    >
        {{ box.name }}
    </button>
</template>

<style scoped>
.result-lines,
.path-world {
    opacity: var(--arrival, 1);
    position: absolute;
}
.result-lines {
    inset: 0;
    width: 100%;
    height: 100%;
    pointer-events: none;
}
.path-lane {
    pointer-events: stroke;
    cursor: pointer;
}
.path-anchor {
    pointer-events: all;
    cursor: pointer;
}
.dim {
    opacity: 0.49;
}
.path-world {
    z-index: 3;
    padding: 0 5px;
    transform: translate(-50%, -50%);
    color: #e2f1ff;
    letter-spacing: 0;
    font: 600 13px/1.2 var(--star-mono);
    overflow: hidden;
    text-overflow: ellipsis;
    white-space: nowrap;
    background: #041325ef;
    border: 1px solid color-mix(in srgb, var(--tint) 66%, #172338);
    border-radius: 6px;
    cursor: pointer;
}
.path-world.compact {
    font-size: 12px;
    padding: 0;
}
.path-world.active,
.path-world:focus-visible {
    border-color: var(--tint);
    background: #1a344b;
}
</style>
