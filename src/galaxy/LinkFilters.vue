<script setup>
import { relationTypes } from '../paper-relations.js';
import { lanes, types } from './atlas.js';

defineProps( { label: String, rail: Boolean, enabled: Set, required: String, locked: Set } );
const emit = defineEmits( [ 'toggle' ] );
</script>

<template>
    <div :class="rail ? 'rail-filters' : 'star-filters'" role="group" :aria-label="label">
        <button
            v-for="type in types"
            :key="type"
            type="button"
            :style="{ '--lane': lanes[ type ].color }"
            :aria-pressed="enabled.has( type )"
            :data-lane="rail ? undefined : type"
            :title="
                locked?.has( type )
                    ? 'A step in your flight plan needs this type'
                    : relationTypes[ type ].description
            "
            :disabled="type === required || locked?.has( type )"
            @click="emit( 'toggle', type )"
        >
            <svg
                width="24"
                height="12"
                viewBox="0 0 24 12"
                fill="none"
                stroke-width="1.8"
                stroke="currentColor"
                aria-hidden="true"
            >
                <path d="M1 6H23" :stroke-dasharray="lanes[ type ].dash" />
                <path v-if="relationTypes[ type ].directed" d="M17 1 23 6 17 11" />
            </svg>
            {{ relationTypes[ type ].label }}
        </button>
    </div>
</template>

<style scoped>
.rail-filters {
    display: grid;
    grid-template-columns: minmax(0, 0.9fr) minmax(0, 1.1fr);
    gap: 6px;
    margin: 16px 0;
}
.rail-filters button {
    display: flex;
    justify-content: center;
    align-items: center;
    gap: 6px;
    font-size: 12px;
    border-color: var(--star-edge);
    background: transparent;
    color: var(--star-muted);
    padding: 8px 4px;
    text-decoration: line-through;
}
.rail-filters svg {
    flex: none;
    width: 20px;
}
.rail-filters button[aria-pressed='true'] {
    color: var(--lane);
    background: color-mix(in srgb, var(--lane) 8%, transparent);
    text-decoration: none;
    border-color: color-mix(in srgb, var(--lane) 40%, transparent);
}
</style>
