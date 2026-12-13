<script setup>
import { ref } from 'vue';
import PaperBody from '../components/PaperBody.vue';
import PaperContents from '../components/PaperContents.vue';
import PaperContext from '../components/PaperContext.vue';
import { paperGroupName } from '../paper-groups.js';

const { page, index } = defineProps( { page: Object, index: Object } );
const group = paperGroupName( page.paper );
const selection = ref( null );
</script>

<template>
    <PaperContents :page="page" :index="index" />
    <article class="paper-article" :data-tone="index.tones.get( group )">
        <PaperBody :page="page" :index="index" @select="selection = $event" />
        <PaperContext :page="page" :index="index" :selection="selection" />
    </article>
</template>
