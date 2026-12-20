<script setup>
import { designGroups } from './resultLabels.js';

const { types } = defineProps( { types: Array } );
</script>

<template>
    <optgroup
        v-for="{ section, groups } in types || designGroups"
        :key="section"
        :label="section === 'theory' ? 'Theory buildings' : 'Experiments and methods'"
    >
        <option v-for="row in groups" :key="row.key" :value="row.key">
            {{ row.name }}{{ row.sites ? ' · ' + row.sites.length : '' }}
        </option>
    </optgroup>
</template>
