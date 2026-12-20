<script setup>
import { computed } from 'vue';
import { countLabel } from './atlas.js';
import { sharedCitations } from './citations.js';
import { citationPath, mapPath, topicPath } from './location.js';
import { sharedPublications } from './publicationFilters.js';
import { topicFields } from './topics.js';
import MapIcon from './MapIcon.vue';
import MarkedPassage from './MarkedPassage.vue';
import PaperAuthors from './PaperAuthors.vue';

const { view, atlas } = defineProps( { view: Object, atlas: Object } );
const emit = defineEmits( [ 'visit' ] );
const shared = computed( () => sharedPublications( atlas, view.from, view.to ) );
const citations = computed( () => sharedCitations( atlas, view.from, view.to ) );
const groups = { references: 'Both cite', citing: 'Cite both' };
const sameArea = computed( () => view.ends[ 0 ].planet.system === view.ends[ 1 ].planet.system );
</script>

<template>
    <div class="pair-matches" tabindex="0">
        <h3>
            {{ sameArea ? 'Same system' : 'Two systems' }}
            <span>{{ countLabel( shared.authors.length, 'shared author name' ) }}</span>
        </h3>
        <div
            v-for="{ planet } in view.ends"
            :key="planet.id"
            class="pair-paper"
            :data-byline="planet.id"
            :style="{ '--area': planet.color }"
        >
            <b>{{ planet.id }}</b>
            <div>
                {{ planet.system }} · {{ planet.paper.year }}
                <PaperAuthors
                    :planet="planet"
                    :atlas="atlas"
                    :shared-with="planet.id === view.from ? view.to : view.from"
                    @visit="emit( 'visit', $event )"
                />
            </div>
        </div>
        <p v-if="shared.authors.length" class="subtle">
            Select a highlighted name for its timeline. Two authors can have the same name.
        </p>
        <button
            class="action secondary compare-maps"
            type="button"
            @click="emit( 'visit', mapPath( view.from, view.to ) )"
        >
            <MapIcon name="orbit" />
            Compare maps
        </button>
        <h3>Shared citations</h3>
        <div class="patterns">
            <button
                v-for="( label, mode ) in groups"
                :key="mode"
                type="button"
                :data-overlap="mode"
                :disabled="!citations[ mode ].length"
                @click="emit( 'visit', citationPath( view.from, view.to, mode ) )"
            >
                <span>{{ label }}</span>
                <strong>{{ citations[ mode ].length }}</strong>
                <MapIcon v-if="citations[ mode ].length" name="next" />
            </button>
        </div>
        <p class="subtle" v-if="citations.references.length || citations.citing.length">
            These counts cover papers in this map. A shared citation cannot establish a direct link.
        </p>
        <p class="subtle" v-else>
            The Atlas lists no common reference and no paper that cites both papers.
        </p>
        <h3>
            Shared topics
            <span>{{ shared.topics.length }}</span>
        </h3>
        <p v-if="!shared.topics.length" class="subtle">
            No topic on this map matches both Atlas records.
        </p>
        <details
            v-for="( term, i ) in shared.topics"
            :key="term.id"
            :data-topic-match="term.id"
            :open="i === 0"
        >
            <summary>
                {{ term.label }}
                <MapIcon name="collapse" />
            </summary>
            <div
                v-for="{ planet } in view.ends"
                :key="planet.id"
                class="pair-paper"
                :data-passage="planet.id"
                :style="{ '--area': planet.color }"
            >
                <b>{{ planet.id }}</b>
                <div>
                    <small>{{ topicFields[ term.matches.get( planet.id ).key ] }}</small>
                    <MarkedPassage :quote="term.matches.get( planet.id )" />
                </div>
            </div>
            <button type="button" class="open-topic" @click="emit( 'visit', topicPath( term ) )">
                View {{ countLabel( term.matches.size, 'paper' ) }} on this topic
                <MapIcon name="next" />
            </button>
        </details>
    </div>
</template>

<style scoped>
.pair-matches {
    padding: 0 18px 18px;
    overflow-y: auto;
    overscroll-behavior: contain;
    overflow-wrap: anywhere;
    font-size: 14px;
    line-height: 1.45;
}
h3,
.pair-paper,
summary,
.patterns button,
.open-topic {
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 10px;
}
h3 {
    font-size: 15px;
    margin: 16px 0 8px;
}
h3:first-child {
    margin-top: 2px;
}
h3 span,
small {
    font-size: 13px;
    font-weight: 530;
    color: var(--star-muted);
    text-align: right;
}
small {
    display: block;
    text-align: left;
}
.pair-paper {
    align-items: start;
    justify-content: start;
    padding: 7px 0;
}
.pair-paper b {
    flex: 0 0 3ch;
    font: bold 14px/1.5 var(--star-mono);
    color: var(--area);
}
.subtle,
.pair-paper :deep(.byline) {
    font-size: 13px;
    margin: 4px 0 0;
    line-height: 1.5;
}
.patterns {
    display: grid;
    grid-template-columns: 1fr 1fr;
    gap: 6px;
    margin-bottom: 9px;
}
.patterns button,
.open-topic {
    background: #081a2c;
    border: 1px solid var(--star-edge);
    color: var(--star-accent);
    padding: 6px 10px;
    min-height: 40px;
    font-size: 14px;
    gap: 5px;
}
.patterns strong {
    margin-left: auto;
    font: bold 14px var(--star-mono);
}
.patterns button:disabled {
    color: var(--star-muted);
    cursor: default;
    opacity: 1;
    border-style: dashed;
}
details {
    border-top: 1px solid var(--star-edge);
}
summary {
    list-style: none;
    min-height: 42px;
    cursor: pointer;
    color: var(--star-accent);
    font-weight: 600;
}
summary::-webkit-details-marker {
    display: none;
}
summary .map-icon {
    transform: rotate(180deg);
}
details[open] .map-icon {
    transform: none;
}
.open-topic {
    margin: 4px 0 12px auto;
}
@media (max-width: 390px) {
    .pair-matches {
        padding-inline: 14px;
    }
    .patterns button {
        padding-inline: 6px;
    }
    h3 {
        flex-wrap: wrap;
        gap: 2px;
    }
}
</style>
