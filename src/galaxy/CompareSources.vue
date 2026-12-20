<script setup>
import { relationTypes } from '../paper-relations.js';
import { lanes } from './atlas.js';
import { comparePath, routePath } from './location.js';
import CompareMatches from './CompareMatches.vue';
import MapIcon from './MapIcon.vue';

const { atlas, view, records, common } = defineProps( {
    atlas: Object,
    view: Object,
    records: Array,
    common: Boolean,
} );
const emit = defineEmits( [ 'visit', 'switch' ] );
function open( { link, selected } ) {
    const choices = selected ? view.ends.map( ( end ) => end.current ) : [];
    emit( 'visit', routePath( link, choices ) );
}
</script>

<template>
    <div class="pair-sections" role="group" aria-label="Compare connections">
        <button type="button" :aria-pressed="!common" @click="emit( 'switch', 'sources' )">
            Direct links
            <span>{{ records.length }}</span>
        </button>
        <button type="button" :aria-pressed="common" @click="emit( 'switch', 'common' )">
            In common
        </button>
    </div>
    <CompareMatches v-if="common" :view="view" :atlas="atlas" @visit="emit( 'visit', $event )" />
    <div v-else class="pair-records" tabindex="0">
        <template v-if="!records.length">
            <p>The Atlas has no direct link between {{ view.from }} and {{ view.to }}.</p>
            <button
                type="button"
                class="action secondary pair-search"
                @click="emit( 'switch', 'path' )"
            >
                <MapIcon name="path" />
                Find a path
            </button>
        </template>
        <p v-else-if="records.some( ( record ) => record.pairs.length )">
            Each button below a link combines two results that its sources list. Select a pair to
            see it on the planets.
        </p>
        <div
            v-for="record in records"
            :key="record.link.id"
            :style="{ '--lane': lanes[ record.link.type ].color }"
            class="pair-record"
        >
            <button
                type="button"
                class="record"
                :data-record="record.link.id"
                @click="open( record )"
            >
                <span>
                    {{ relationTypes[ record.link.type ].label }}
                    <small>
                        {{ record.link.from }}
                        {{ relationTypes[ record.link.type ].directed ? '→' : '—' }}
                        {{ record.link.to }}
                    </small>
                </span>
                View sources
                <MapIcon name="next" />
            </button>
            <div v-if="record.pairs.length" class="listed-pairs">
                <button
                    v-for="pair in record.pairs"
                    :key="pair[ 0 ].code + '/' + pair[ 1 ].code"
                    type="button"
                    :aria-pressed="pair.every( ( item, i ) => view.ends[ i ].current === item )"
                    :title="pair.map( ( site ) => site.textTitle ).join( ' · ' )"
                    @click="emit( 'visit', comparePath( view.from, view.to, pair ) )"
                >
                    {{ view.from }} {{ pair[ 0 ].code }}
                    <span>+</span>
                    {{ view.to }} {{ pair[ 1 ].code }}
                </button>
            </div>
            <p class="subtle" v-else>This link does not list results from both papers.</p>
        </div>
        <p v-if="records.length" class="subtle">
            A link alone cannot establish a proof dependency.
        </p>
    </div>
</template>

<style scoped>
.pair-sections {
    display: grid;
    grid-template-columns: repeat(2, 1fr);
    margin: 0 18px 12px;
    border-bottom: 1px solid var(--star-edge);
}
.pair-sections button {
    border-radius: 0;
    min-height: 38px;
    background: transparent;
    color: var(--star-muted);
    font-size: 14px;
    font-weight: 620;
    border: 0;
    border-bottom: 2px solid transparent;
    padding: 3px;
}
.pair-sections button[aria-pressed='true'] {
    color: var(--star-accent);
    border-bottom-color: currentColor;
}
.pair-sections span {
    font: 13px var(--star-mono);
    margin-left: 3px;
}
.pair-records {
    padding: 0 18px 18px;
    overflow-y: auto;
    overscroll-behavior: contain;
    font-size: 14px;
}
.pair-records p {
    margin: 0 0 12px;
}
.pair-record {
    border-top: 1px solid var(--star-edge);
    padding: 10px 0;
}
.record,
.listed-pairs {
    display: flex;
    align-items: center;
    gap: 6px;
}
.record {
    width: 100%;
    padding: 8px 0;
    font-size: 13px;
    background: transparent;
    border: none;
    color: var(--star-accent);
    text-align: left;
}
.record span {
    margin-right: auto;
    color: var(--lane);
    font-size: 15px;
    font-weight: 600;
}
.record small {
    display: block;
    font: 12px var(--star-mono);
    padding-top: 4px;
    color: var(--star-muted);
}
.listed-pairs {
    flex-wrap: wrap;
}
.listed-pairs button {
    color: var(--star-ink);
    font: 13px var(--star-mono);
    padding: 6px 10px;
    min-height: 38px;
    border: 1px solid var(--star-edge);
    background: #081a2c;
}
.listed-pairs span {
    color: var(--star-muted);
}
.listed-pairs button[aria-pressed='true'] {
    border-color: var(--lane);
    color: var(--lane);
}
</style>
