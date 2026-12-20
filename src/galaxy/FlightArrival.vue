<script setup>
import { computed } from 'vue';
import { rich } from '../reading.js';
import MapIcon from './MapIcon.vue';

const { planet, layout, playing } = defineProps( {
    planet: Object,
    layout: Object,
    playing: Boolean,
} );
defineEmits( [ 'land', 'pause' ] );
const theory = computed( () => planet.sites.filter( ( site ) => site.section === 'theory' ).length );
const space = computed( () => {
    const { width, height } = layout;
    // Use the empty strip above or beside the planet, including its rings.
    const outer = Math.min( width, height ) * 0.394 + 12;
    const side = width / 2 - outer;
    const top = height / 2 - outer;
    const across = side >= 260 && height >= 206;
    const above = top >= 124 && width >= 270;
    const room = across ? height : top;
    return {
        width: Math.min( 340, across ? side - 22 : width - 24 ),
        summary: across || above,
        question: ( across || above ) && room >= 320,
        labels: ( across || above ) && room >= 425,
        short: side < 141 && top < 60,
    };
} );
</script>

<template>
    <aside
        class="flight-arrival"
        :style="{ '--space': space.width + 'px' }"
        :aria-label="'Arrival at ' + planet.id"
    >
        <button
            type="button"
            data-flight-control="land"
            :data-flight-land="planet.id"
            :aria-label="'Land on ' + planet.id"
            @pointerdown="$emit( 'pause' )"
            @focus="$emit( 'pause' )"
            @click="$emit( 'land' )"
        >
            <MapIcon name="land" />
            <span>
                Land
                <template v-if="!space.short">on {{ planet.id }}</template>
            </span>
        </button>
        <div v-if="!playing && space.summary" class="arrival-summary">
            <div class="arrival-counts">
                <span>{{ theory }} theory</span>
                <span>{{ planet.sites.length - theory }} numerical</span>
            </div>
            <ul
                v-if="planet.sites.length"
                aria-label="Results by check status"
                :class="{ named: space.labels }"
            >
                <li
                    v-for="{ key, n, signal, label } in planet.checks.sectors"
                    :key="key"
                    :style="{ color: signal.color }"
                    :aria-label="n + ' · ' + label"
                    :title="n + ' · ' + label"
                >
                    <span aria-hidden="true">{{ signal.symbol }}</span>
                    {{ n }}
                    <small v-if="space.labels">{{ label }}</small>
                </li>
            </ul>
            <small v-if="space.labels && planet.hasAiReview">Some checks use AI review.</small>
            <p
                v-if="space.question && planet.paper.demoQuestion"
                v-html="rich( planet.paper.demoQuestion )"
            ></p>
        </div>
    </aside>
</template>

<style scoped>
.flight-arrival {
    position: absolute;
    inset: clamp(8px, 2.1%, 22px) clamp(10px, 2%, 22px) auto auto;
    display: grid;
    justify-items: end;
    gap: 8px;
    pointer-events: none;
}
.flight-arrival button {
    display: inline-flex;
    align-items: center;
    gap: 6px;
    color: #ffdda8;
    border: 1px solid #ffde9e80;
    border-radius: 5px;
    background: #2a2119ee;
    font-size: 14px;
    min-height: 38px;
    padding: 6px 12px;
    pointer-events: auto;
    font-weight: 620;
    white-space: nowrap;
}
.flight-arrival button:hover {
    background: #51391d;
}
.arrival-summary {
    display: grid;
    gap: 8px;
    width: var(--space);
    max-width: 100%;
    padding: 10px 14px;
    background: #031122e6;
    border: 1px solid var(--star-edge);
    border-radius: 6px;
    pointer-events: auto;
}
.arrival-counts,
ul,
li {
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 10px;
    margin: 0;
    padding: 0;
    color: var(--star-ink);
    font: 560 13px/1.4 var(--star-mono);
}
ul {
    justify-content: flex-start;
    flex-wrap: wrap;
    gap: 6px 20px;
}
li {
    gap: 5px;
}
li span {
    font-size: 16px;
}
.named {
    display: grid;
    justify-items: start;
    gap: 3px;
}
.named span {
    width: 20px;
    text-align: center;
}
.arrival-summary small {
    color: #bcd2e3;
    font:
        500 13px/1.35 system-ui,
        sans-serif;
}
.named li small {
    margin-left: 4px;
    color: #eef6ff;
    text-align: left;
}
p {
    font-size: 14px;
    line-height: 1.45;
    margin: 2px 0 3px;
    padding-top: 10px;
    border-top: 1px solid var(--star-edge);
    color: #d7eafb;
    user-select: text;
}
@media (max-height: 424px) {
    .flight-arrival button {
        padding: 3px 8px;
        min-height: 30px;
        font-size: 13px;
    }
}
</style>
