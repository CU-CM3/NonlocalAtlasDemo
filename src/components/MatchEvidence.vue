<script setup>
import { ref } from 'vue';
import { rich } from '../reading.js';
import { matchSnippet } from '../result-search.js';

defineProps( { row: Object } );
const open = ref( false );
</script>

<template>
    <details
        v-if="row.passages.length"
        :key="row.words.join( ' ' )"
        class="match-evidence"
        @toggle="open = $event.target.open"
    >
        <summary>
            Matched in {{ row.passages.length }}
            {{ row.passages.length === 1 ? 'passage' : 'passages' }}
        </summary>
        <ul v-if="open">
            <li v-for="( field, i ) in row.passages" :key="i">
                <strong>{{ field.label }}</strong>
                <template v-for="( part, j ) in matchSnippet( field.value, row.words )" :key="j">
                    {{ j ? ' ' : '' }}
                    <mark v-if="part.matched" :title="part.text" v-html="rich( part.text )"></mark>
                    <span v-else v-html="rich( part.text )"></span>
                </template>
            </li>
        </ul>
    </details>
</template>

<style scoped>
.match-evidence {
    margin-top: 8px;
    color: var(--green);
    font-size: 14px;
}
summary {
    cursor: pointer;
    width: fit-content;
    padding: 4px 0;
}
ul {
    list-style: none;
    margin: 6px 0 0;
    padding: 0 14px;
    background: var(--soft);
    color: var(--atlas-ink);
    border-left: 3px solid #b2cebf;
    line-height: 1.55;
}
li {
    padding: 9px 0;
    overflow-wrap: anywhere;
}
li + li {
    border-top: 1px solid var(--line);
}
strong {
    display: block;
    font-size: 13px;
    color: var(--green);
}
mark {
    background: #f8e8a9;
    color: #293718;
    border-radius: 2px;
}
</style>
