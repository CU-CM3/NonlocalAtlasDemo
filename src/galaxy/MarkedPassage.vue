<script setup>
import { rich } from '../reading.js';
import { quoteParts } from './mentions.js';
defineProps( { quote: Object } );
</script>

<template>
    <template v-for="( part, i ) in quoteParts( quote )" :key="i">
        <mark v-if="part.marked">{{ part.text }}</mark>
        <span v-else v-html="rich( part.text )"></span>
    </template>
</template>

<style scoped>
mark {
    background: #543e20;
    color: #ffe6ae;
    font-weight: 640;
}
</style>
