<script setup>
import { computed } from 'vue';
import { relationTypes } from '../paper-relations.js';
import { countLabel } from './atlas.js';
import MapCallout from './MapCallout.vue';

const { points, peer, lines, layout } = defineProps( {
    points: Array,
    peer: String,
    lines: Array,
    layout: Object,
} );
const body = computed( () => points.find( ( p ) => p.planet?.id === peer ) );
const links = computed( () => lines.filter( ( line ) => line.chosen ) );
const compact = computed( () => layout.width < 510 || layout.height < 360 );
const obstacles = computed( () => {
    const center = points[ 0 ];
    const { x, y } = body.value;
    const path = [ 0.2, 0.4, 0.6, 0.8 ].map( ( t ) => ( {
        x: x * t + center.x * ( 1 - t ),
        y: y * t + center.y * ( 1 - t ),
        r: 18,
    } ) );
    return [ ...points, ...path ];
} );
</script>

<template>
    <MapCallout
        v-if="body"
        :layout="layout"
        :obstacles="obstacles"
        :anchor="{ ...body, r: body.hit + 4 }"
        :tint="body.color"
        :class="{ 'compact-note': compact }"
        style="--note-width: 252px"
    >
        <div class="neighbor-card" :class="{ compact }">
            <small>{{ peer }} · {{ body.planet.paper.year }}</small>
            <strong>{{ body.planet.name }}</strong>
            <span v-if="!compact">{{ body.planet.system }}</span>
            <template v-if="compact && links.length > 1">
                · {{ countLabel( links.length, 'link' ) }}
            </template>
            <template v-else>
                <div v-for="{ link, color, directed } in links" :key="link.id" :style="{ color }">
                    {{ relationTypes[ link.type ].label }}
                    <b>{{ link.from }} {{ directed ? '→' : '—' }} {{ link.to }}</b>
                </div>
            </template>
        </div>
    </MapCallout>
</template>

<style scoped>
small,
b {
    font: 600 12px var(--star-mono);
    white-space: nowrap;
}
small {
    color: var(--tint);
    letter-spacing: 0.05em;
}
strong {
    display: block;
    font-size: 16px;
    margin-block: 3px;
}
span {
    display: block;
    color: var(--star-muted);
    margin-bottom: 7px;
}
.neighbor-card > div {
    display: flex;
    gap: 8px;
    align-items: center;
    justify-content: space-between;
    padding-top: 4px;
}
.compact strong {
    display: inline;
    font-size: inherit;
    margin-left: 6px;
}
.compact > div {
    padding-top: 0;
}
</style>
