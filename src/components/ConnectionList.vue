<script setup>
import { linkHref } from '../router/index.js';
import { relationTypes } from '../paper-relations.js';

const { links, items, paperId } = defineProps( { links: Array, items: Map, paperId: String } );
function label( id ) {
    const paper = items.get( id );
    return paper.shortTitle + ' (' + paper.year + ')';
}
</script>

<template>
    <ul class="connection-list">
        <li v-for="link in links" :key="link.id">
            <a :href="linkHref( link.id )">
                <span v-if="paperId && link.type === 'citation'">
                    {{ label( link.from === paperId ? link.to : link.from ) }}
                    <small>{{ link.sources[ 0 ].locator }}</small>
                </span>
                <span v-else>
                    <small :style="{ '--relation-color': relationTypes[ link.type ].color }">
                        {{ relationTypes[ link.type ].label }}
                    </small>
                    {{ label( link.from ) }}
                    {{ relationTypes[ link.type ].directed ? '→' : 'and' }}
                    {{ label( link.to ) }}
                </span>
                <span aria-hidden="true">→</span>
            </a>
        </li>
    </ul>
</template>
