<script setup>
import { computed } from 'vue';
import { rich } from '../reading.js';
import { sections } from './atlas.js';
import { locationReason } from './distances.js';
import MapCallout from './MapCallout.vue';
import PreviewLocator from './PreviewLocator.vue';

const { pin, layout, pins, opposite, hiddenPose, nearby, peerBehind } = defineProps( {
    pin: Object,
    layout: Object,
    pins: Array,
    opposite: Object,
    hiddenPose: Object,
    nearby: Object,
    peerBehind: Boolean,
} );
const site = computed( () => pin.site );
const separate = computed( () => !!hiddenPose && !opposite );
const anchor = computed( () =>
    opposite
        ? {
              x: opposite.x - Math.max( 0, opposite.w - opposite.h ) / 2,
              y: opposite.y,
              r: opposite.h / 2,
              edges: true,
          }
        : separate.value
          ? { x: layout.width / 2, y: layout.height, r: 0, edges: true, detached: true }
          : { ...pin, r: Math.min( 32, Math.max( 12, pin.r ) ), edges: !!nearby },
);
const compact = computed( () => layout.width < 310 || layout.height < 315 );
const short = computed( () => !!nearby && layout.height < 400 && layout.width < 630 );
</script>

<template>
    <MapCallout
        :anchor="anchor"
        :obstacles="pins"
        :layout="layout"
        :tint="site.signal.color"
        :class="{ 'compact-note': compact, 'short-note': short }"
        style="--note-width: 354px"
    >
        <div
            class="site-tip"
            :class="{ brief: compact, short }"
            :data-preview-code="site.code"
            :data-out-of-view="separate || undefined"
        >
            <PreviewLocator
                v-if="separate && !compact && nearby"
                :sites="layout.sites"
                :pose="hiddenPose"
                :first="site"
                :second="nearby.site"
            />
            <div class="result-id">
                <span v-if="hiddenPose && pin.cosine < 0" data-preview-far>Far side ·</span>
                <span v-else-if="separate">Out of view ·</span>
                <b>{{ site.code }}</b>
                <span v-if="layout.width > 250 && !( hiddenPose && compact && layout.width < 360 )">
                    {{ site.building.label || sections[ site.section ] }}
                </span>
                <span>{{ site.signal.symbol }} {{ site.statusLabel }}</span>
            </div>
            <strong v-if="!compact" v-html="rich( site.claim.title )"></strong>
            <div v-if="nearby" class="spacing" :data-preview-peer="nearby.site.code">
                <span>
                    {{
                        nearby.filtered
                            ? 'Nearest match'
                            : nearby.nearest
                              ? 'Nearest'
                              : 'Distance to'
                    }}
                    <b>
                        <i v-if="peerBehind" role="img" aria-label="Far side"></i>
                        {{ nearby.site.code }}
                    </b>
                    · {{ nearby.pair.angle.toFixed( 1 ) }}°
                </span>
                <span v-if="!compact || ( layout.width >= 248 && layout.height >= 140 )">
                    {{
                        compact && nearby.reason.length > 18
                            ? locationReason( nearby.pair )
                            : nearby.reason
                    }}
                </span>
            </div>
        </div>
    </MapCallout>
</template>

<style scoped>
.result-id {
    color: var(--tint);
    line-height: 16px;
}
.result-id b {
    margin-right: 5px;
    font-family: var(--star-mono);
}
.result-id span + span::before {
    content: ' · ';
}
.spacing {
    clear: both;
    display: flex;
    gap: 3px 12px;
    align-items: baseline;
    justify-content: space-between;
    flex-wrap: wrap;
    color: var(--star-muted);
    border-top: 1px solid var(--star-edge);
    margin-top: 8px;
    padding-top: 6px;
    font-size: 13px;
}
.spacing b {
    color: var(--star-ink);
    font-family: var(--star-mono);
}
.spacing i {
    display: inline-block;
    width: 9px;
    height: 9px;
    border-radius: 50%;
    border: 1px solid #c2def3;
    background: linear-gradient(90deg, #041120 50%, #c2def3 50%);
    margin-right: 3px;
}
.short .spacing {
    margin-top: 4px;
    padding-top: 3px;
}
.brief .spacing {
    font-size: 12px;
    margin-top: 1px;
    padding-top: 1px;
    border-top: 0;
}
strong {
    display: -webkit-box;
    -webkit-box-orient: vertical;
    -webkit-line-clamp: 3;
    overflow: hidden;
    overflow-wrap: anywhere;
    margin-top: 4px;
    line-height: 1.4;
    font-size: 14px;
}
.short strong {
    -webkit-line-clamp: 1;
    margin-top: 2px;
}
</style>
