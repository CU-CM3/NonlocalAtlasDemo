<script setup>
import { computed } from 'vue';
import { comparisonHref } from '../router/index.js';
import MapIcon from './MapIcon.vue';

const { from, to, chart } = defineProps( { from: Object, to: Object, chart: Boolean } );
const emit = defineEmits( [ 'locate', 'open' ] );
const reader = computed( () => comparisonHref( from, to ) );
</script>

<template>
    <div class="pair-tools">
        <button
            type="button"
            class="action secondary"
            :data-locations="chart || undefined"
            :data-measure-mention="!chart || undefined"
            :aria-haspopup="chart ? 'dialog' : undefined"
            @click="emit( 'locate' )"
        >
            <MapIcon name="orbit" />
            {{ chart ? 'Distance chart' : 'Measure distance' }}
        </button>
        <a
            class="action secondary"
            data-read-pair
            :href="reader"
            @click.left.exact.prevent="emit( 'open', reader, $event.currentTarget )"
        >
            <MapIcon name="compare" />
            Compare results
        </a>
    </div>
</template>

<style scoped>
.pair-tools {
    display: flex;
    gap: 7px;
    flex-wrap: wrap;
    margin-bottom: 12px;
}
.pair-tools .action.secondary {
    flex: 1 0 auto;
    min-height: 40px;
    padding: 6px 8px;
    font-size: 14px;
}
@container galaxy-rail (width < 360px) {
    .pair-tools .action.secondary {
        font-size: 13px;
        padding-inline: 5px;
    }
}
@container galaxy-rail (275px <= width < 330px) {
    .pair-tools svg {
        display: none;
    }
}
</style>
