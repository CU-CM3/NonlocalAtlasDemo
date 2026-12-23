<script setup>
defineProps( { record: Object } );
</script>

<template>
    <div v-if="record" class="lean-reference">
        <strong>{{ record.kind ? 'Lean verification · ' + record.label : record.label }}</strong>
        <span>{{ record.scope }}</span>
        <a v-for="d in record.declarations" :key="d.name" :href="d.href">{{ d.name }} ↗</a>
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
