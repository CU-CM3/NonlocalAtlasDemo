<script setup>
import { nextTick, ref } from 'vue';
import { confidenceLabels } from '../contributions.js';
import { rich } from '../reading.js';
import { resultHref } from '../result-search.js';
import MatchEvidence from './MatchEvidence.vue';
import SaveResult from './SaveResult.vue';

const { rows, filters } = defineProps( { rows: Array, filters: String } );
const limit = ref( 3 );
const list = ref( null );
async function showAll() {
    const firstNew = limit.value;
    limit.value = rows.length;
    await nextTick();
    list.value?.children[ firstNew ]?.querySelector( 'a' ).focus();
}
</script>

<template>
    <details class="paper-matches" :open="!!rows.length">
        <summary>
            <strong v-if="rows.length">
                {{ rows.length }} matching {{ rows.length === 1 ? 'result' : 'results' }}
            </strong>
            <strong v-else>No matching results in this paper</strong>
        </summary>
        <p>{{ filters }}</p>
        <ol v-if="rows.length" ref="list">
            <li v-for="row in rows.slice( 0, limit )" :key="row.section + row.claim.id">
                <small>
                    {{ row.section === 'theory' ? 'Theory' : 'Numerical' }}
                    <template v-if="row.claim.number && row.claim.number !== 'Contribution'">
                        · {{ row.claim.number }}
                    </template>
                    · {{ confidenceLabels[ row.status ] }}
                </small>
                <a :href="resultHref( row )" v-html="rich( row.claim.title )"></a>
                <MatchEvidence :row="row" />
                <SaveResult :row="row" />
            </li>
        </ol>
        <button v-if="rows.length > limit" type="button" @click="showAll">
            Show all {{ rows.length }} matches
        </button>
    </details>
</template>

<style scoped>
.paper-matches {
    margin: 0 0 22px;
    padding: 14px 16px;
    border: 1px solid var(--line);
    border-radius: 8px;
    overflow-wrap: anywhere;
    line-height: 1.45;
}
summary {
    color: var(--green);
}
p,
small {
    margin: 4px 0;
    color: var(--muted);
    font-size: 14px;
}
ol {
    list-style: none;
    padding: 0;
    margin: 12px 0 0;
}
li {
    padding: 10px 0;
    border-top: 1px solid var(--line);
}
li:last-child {
    padding-bottom: 0;
}
.save-result {
    margin-top: 8px;
}
a {
    display: block;
    margin-top: 3px;
    font:
        18px/1.35 Georgia,
        serif;
    text-decoration-color: #aac5b6;
}
button {
    margin-top: 14px;
    color: var(--green);
    font-size: 14px;
}
</style>
