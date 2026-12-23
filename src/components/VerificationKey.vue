<script setup>
import { computed } from 'vue';
import { marks, markCounts } from '../verification.js';

const props = defineProps( { rows: Array } );
const groups = computed( () =>
    props.rows ? markCounts( props.rows ) : Object.keys( marks ).map( ( key ) => ( { key } ) ),
);
</script>

<template>
    <div v-if="groups.length" class="check-key" aria-label="Verification markers">
        <strong>{{ rows ? 'Checks' : 'Verification markers' }}</strong>
        <span v-for="{ key, count } in groups" :key="key" :title="marks[ key ].hint">
            <i :data-check="key" aria-hidden="true"></i>
            {{ marks[ key ].label }}
            <b v-if="count">{{ count }}</b>
        </span>
    </div>
</template>
<style scoped>
.check-key {
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    gap: 7px 16px;
    color: var(--muted);
    font:
        13px/1.45 system-ui,
        sans-serif;
    margin: 0 0 14px;
}
.check-key strong,
.check-key b {
    color: var(--ink, #173932);
}
.check-key span {
    display: inline-flex;
    align-items: center;
    gap: 6px;
}
.check-key i {
    width: 20px;
}
.confidence-key .check-key {
    margin: 18px 0 0;
    gap: 7px;
    flex-direction: column;
    align-items: start;
}
</style>
