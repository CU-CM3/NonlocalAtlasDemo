<script setup>
import { computed } from 'vue';
import { countLabel } from './atlas.js';

const { body, caption, withIds, atName, emphasized } = defineProps( {
    body: Object,
    caption: Object,
    withIds: Boolean,
    atName: Boolean,
    emphasized: Boolean,
} );

// Put the keyboard stop at the caption when the planet is tiny or
// a building has its own button on top. Keep the globe clickable too.
const anchor = computed( () => ( ( withIds || atName ) && caption ? caption : body ) );
const offset = ( delta ) => 'calc(50% + ' + delta + 'px)';
const box = computed( () => ( {
    left: anchor.value.x + 'px',
    top: anchor.value.y + 'px',
    width: anchor.value.w ? Math.max( 24, anchor.value.w ) + 'px' : undefined,
    height: anchor.value.h ? Math.max( 24, anchor.value.h ) + 'px' : undefined,
    '--tint': body.color,
    '--diameter': 2 * body.hit + 'px',
    zIndex: body.layer,
} ) );
</script>

<template>
    <button
        type="button"
        class="celestial-target"
        :class="{ labeled: anchor === caption }"
        :style="box"
    >
        <span
            aria-hidden="true"
            class="orbit-hit"
            :style="{
                left: offset( body.x - anchor.x ),
                top: offset( body.y - anchor.y ),
            }"
        ></span>
        <span
            v-if="caption"
            aria-hidden="true"
            :data-caption="body.key"
            class="star-caption"
            :class="{
                active: emphasized,
                compact: caption.compact,
                primary: body.center,
                mono: caption.mono,
                'paper-id': withIds && body.planet && !caption.title,
                'paper-title': caption.title,
            }"
            :style="{
                left: offset( caption.x - anchor.x ),
                top: offset( caption.y - anchor.y ),
                width: caption.w + 'px',
                fontSize: caption.font + 'px',
            }"
        >
            <span>
                {{
                    caption.title
                        ? body.planet.name
                        : !atName && body.planet
                          ? body.planet.id
                          : caption.name
                }}
            </span>
            <small v-if="caption.title || ( atName && !caption.compact )">
                {{ body.planet.id }} · {{ body.planet.paper.year }}
            </small>
            <small v-else-if="body.system && !caption.compact">
                {{ countLabel( body.system.planets.length, 'paper' ) }}
            </small>
        </span>
    </button>
</template>

<style scoped>
.celestial-target,
.orbit-hit {
    pointer-events: auto;
    width: var(--diameter);
    height: var(--diameter);
    border-radius: 50%;
}
.celestial-target.labeled {
    border-radius: 4px;
}
.orbit-hit,
.star-caption {
    position: absolute;
    transform: translate(-50%, -50%);
}
.orbit-hit::after {
    position: absolute;
    inset: -3px;
    border: 1px solid var(--tint);
    border-radius: 50%;
    pointer-events: none;
}
.active .orbit-hit::after,
.celestial-target:focus-visible .orbit-hit::after {
    content: '';
    outline: 1px dotted #ffffffa3;
    outline-offset: 4px;
    box-shadow: 0 0 12px #a3eaff63;
}
.connected:not(.active) .orbit-hit::after {
    content: '';
    border-style: dashed;
    opacity: 0.9;
    box-shadow: 0 0 9px var(--tint);
}
.celestial-target:is(.pinned, .partner) .orbit-hit::after {
    content: '';
    border: 2px solid var(--tint);
    outline: 1px solid #effaffac;
    outline-offset: 3px;
    box-shadow: 0 0 14px var(--tint);
    opacity: 1;
}
.celestial-target.partner .orbit-hit::after {
    outline-style: dashed;
}
.match .orbit-hit::before {
    content: '';
    position: absolute;
    inset: 0;
    border: 2px solid #ffdc8f;
}
.grouped.match .orbit-hit::before {
    border-radius: 50%;
}
.paper-id {
    display: grid;
    min-height: 24px;
    align-items: center;
    font-variant-numeric: tabular-nums;
    color: var(--tint);
}
.paper-title {
    border: 1px solid color-mix(in srgb, var(--tint) 56%, transparent);
    background: linear-gradient(105deg, #11263af7, #061423fa);
    padding: 6px 4px;
    border-radius: 5px;
    color: var(--star-ink);
}
.pinned .paper-title {
    border-left: 3px solid var(--tint);
}
.paper-id > span {
    margin-inline: 1px;
    padding-block: 2px;
    background: #061122dc;
    border-radius: 4px;
    box-shadow: inset 0 0 0 1px #d4eaff33;
}
.paper-id.active > span,
.connected .paper-id > span {
    color: #fff;
    box-shadow: inset 0 0 0 1px var(--tint);
}
.pinned .paper-id > span {
    background: var(--tint);
    color: #051427;
    text-shadow: none;
    box-shadow: 0 0 0 1px #071828;
}
</style>
