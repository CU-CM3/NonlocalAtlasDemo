<script setup>
import { computed } from 'vue';
import { publicationPath } from './location.js';
import { publicationFilters } from './publicationFilters.js';

const { atlas, planet, enabled, sharedWith } = defineProps( {
    atlas: Object,
    planet: Object,
    enabled: Set,
    sharedWith: String,
} );
const emit = defineEmits( [ 'visit' ] );
const byline = computed( () => {
    const { byKey } = publicationFilters( atlas );
    return planet.paper.authors.map( ( name ) => {
        const choice = byKey.get( 'author/' + name );
        if ( !choice || choice.matches.size < 2 || ( sharedWith && !choice.matches.has( sharedWith ) ) )
            return { name };
        const label = 'Timeline for ' + name + ' · ' + choice.matches.size + ' papers';
        return { name, label, href: publicationPath( choice, enabled ) };
    } );
} );
</script>

<template>
    <p class="subtle byline" :class="{ shared: sharedWith }">
        <template v-for="( author, i ) in byline" :key="i">
            {{ i ? ', ' : '' }}
            <a
                v-if="author.href"
                :data-author="author.name"
                :href="author.href"
                :title="author.label"
                :aria-label="author.label"
                @click.left.exact.prevent="emit( 'visit', author.href )"
            >
                {{ author.name }}
            </a>
            <template v-else>{{ author.name }}</template>
        </template>
    </p>
</template>

<style scoped>
.byline a {
    color: inherit;
    text-decoration: underline dotted #76cbff96;
    text-underline-offset: 3px;
}
.byline a:is(:hover, :focus-visible) {
    color: var(--star-accent);
    text-decoration-style: solid;
}
.byline.shared a {
    color: #ffe6ae;
    background: #543e20;
    text-decoration: underline;
    text-underline-offset: 2px;
}
</style>
