<script setup>
import { marks } from '../verification.js';
defineProps( { record: Object } );
</script>

<template>
    <div v-if="record" class="lean-reference">
        <strong v-if="record.kind">
            <span class="check-tag" :data-check="record.kind">{{ marks[ record.kind ].label }}</span>
        </strong>
        <strong v-else>{{ record.label }}</strong>
        <span>{{ record.scope }}</span>
        <div v-for="d in record.declarations" :key="d.name">
            <span
                v-if="d.kind && record.declarations.length > 1"
                class="check-tag"
                :data-check="d.kind"
            >
                {{ marks[ d.kind ].label }}
            </span>
            <a :href="d.href">{{ d.name }} ↗</a>
        </div>
        <a v-if="!record.kind" :href="record.href">View coverage ↗</a>
    </div>
    <p v-else role="status">Lean index unavailable. Reload to check this result version.</p>
</template>

<style scoped>
.lean-reference {
    display: grid;
    gap: 5px;
    margin: 12px 0 16px;
    padding: 8px 0 8px 12px;
    border-left: 3px solid #77a99c;
    line-height: 1.52;
    overflow-wrap: anywhere;
}
.lean-reference strong {
    color: #234c43;
}
.lean-reference a {
    display: block;
    min-width: 0;
    font:
        0.93em/1.55 ui-monospace,
        Consolas,
        monospace;
    color: #195949;
    text-decoration: underline;
    text-underline-offset: 2px;
}
</style>
