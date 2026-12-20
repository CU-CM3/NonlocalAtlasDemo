<script setup>
import { computed } from 'vue';
import { rotate } from './layout.js';
import { hemispherePoint } from './geography.js';
import { countLabel } from './atlas.js';

const { pose, sites, box, active, lights, neighbor, arc } = defineProps( {
    pose: Object,
    sites: Array,
    box: Object,
    active: String,
    neighbor: String,
    arc: String,
    lights: Map,
} );
const emit = defineEmits( [ 'turn' ] );

// An equal-area projection of the opposite hemisphere. Reverse east and
// keep north up, exactly as in the view after the half turn.
const dots = computed( () => {
    const dots = [];
    for ( const { normal, key, site } of sites ) {
        const { x, y, side } = hemispherePoint( rotate( normal, pose ) );
        if ( side > 0 ) continue;
        dots.push( {
            key,
            x: 30 * x,
            y: 30 * y,
            dish: site.section === 'numerical',
            color: site.signal.color,
        } );
    }
    return dots;
} );
const experiments = computed( () => dots.value.filter( ( d ) => d.dish ).length );
const pointed = computed( () => dots.value.some( ( d ) => d.key === active ) );
</script>

<template>
    <button
        type="button"
        class="far-side"
        :class="box.mode"
        :data-other-side="dots.length"
        :style="{
            left: box.x + 'px',
            top: box.y + 'px',
            width: box.w + 'px',
            height: box.h + 'px',
        }"
        aria-keyshortcuts="End"
        :aria-label="'Turn to the far side · ' + countLabel( dots.length, 'building' )"
        :title="
            'Turn to the far side (End) · ' + ( dots.map( ( d ) => d.key ).join( ', ' ) || 'No buildings' )
        "
        @click="emit( 'turn' )"
    >
        <svg aria-hidden="true" viewBox="-42 -42 84 84" fill="none" stroke="currentColor">
            <circle r="33" fill="#071b2ded" stroke-opacity="0.58" />
            <g stroke-opacity="0.33">
                <ellipse rx="16.5" ry="33" />
                <path d="M0 -33V33 M-33 0H33 M-28 -17H28 M-28 17H28" />
            </g>
            <path
                v-if="arc"
                data-preview-back
                :d="arc"
                transform="scale(.3)"
                stroke="#f5fbff"
                stroke-dasharray="8 10"
                stroke-linecap="round"
                stroke-width="5"
            />
            <g
                v-for="dot in dots"
                :key="dot.key"
                :transform="'translate(' + dot.x + ' ' + dot.y + ')'"
                :opacity="lights && !lights.has( dot.key ) ? 0.52 : 1"
                :fill="dot.color"
                stroke="#021020"
                stroke-width="1.3"
            >
                <circle v-if="dot.dish" r="5" />
                <path v-else d="M-4 -4h8v8h-8Z" />
                <circle
                    v-if="lights?.has( dot.key )"
                    :stroke="dot.key === active || dot.key === neighbor ? '#fff' : dot.color"
                    :stroke-dasharray="dot.key === neighbor ? '4 3' : undefined"
                    :data-nearest-back="dot.key === neighbor ? dot.key : undefined"
                    r="7.5"
                    stroke-width="2"
                    fill="none"
                />
            </g>
            <path d="M-38 0a38 38 0 0 1 69 -22m-10 -2 11 3-1.5 -11" stroke-width="2.2" />
        </svg>
        <span v-if="box.mode !== 'icon'">
            <strong>{{ pointed ? active : box.mode === 'mini' ? 'Flip' : 'Far side' }}</strong>
            <small v-if="box.mode === 'wide'">
                {{ dots.length - experiments }} T · {{ experiments }} N
            </small>
        </span>
    </button>
</template>

<style scoped>
.galaxy-stage .far-side {
    z-index: 3;
    display: flex;
    flex-direction: column;
    align-items: center;
    justify-content: center;
    color: var(--star-accent);
    border-radius: 10px;
    gap: 1px;
    font-size: 12px;
    opacity: var(--arrival, 1);
}
.galaxy-stage .far-side.wide {
    flex-direction: row;
    gap: 9px;
    font-size: 14px;
}
.far-side svg {
    min-height: 0;
    height: 100%;
    max-width: 100%;
    filter: drop-shadow(0 1px 4px #0009);
}
.galaxy-stage .far-side.small,
.galaxy-stage .far-side.mini {
    font-size: 11px;
}
.far-side span {
    display: grid;
    gap: 4px;
    white-space: nowrap;
    text-align: left;
    text-shadow:
        0 1px 3px #020917,
        0 0 5px #030e19;
}
.far-side strong {
    font-weight: 600;
}
.far-side small {
    color: var(--star-ink);
    font: 12px var(--star-mono);
}
.galaxy-stage .far-side:hover {
    color: #f6fcff;
    background-color: #15324a9c;
}
</style>
