<script setup>
import { computed } from 'vue';
import { relationTypes } from '../paper-relations.js';
import { countLabel } from './atlas.js';
import { mentionPath, resultOrbitHref, routePath } from './location.js';
import { resultConnection } from './resultPaths.js';
import { mentionFields } from './mentions.js';
import { jointSources, sharedPassages } from './distances.js';
import MapIcon from './MapIcon.vue';
import MarkedPassage from './MarkedPassage.vue';

const { planet, pair, atlas, center, landed } = defineProps( {
    planet: Object,
    pair: Object,
    atlas: Object,
    center: Object,
    landed: Boolean,
} );
const emit = defineEmits( [ 'visit' ] );
const together = computed( () => jointSources( planet, pair, atlas.links ) );
const route = computed( () => resultConnection( atlas, center, pair.a === center ? pair.b : pair.a ) );
</script>

<template>
    <div class="location-sources">
        <h3>Why these locations?</h3>
        <p v-if="!pair.pull">
            The map found no direct match between these records. Their positions depend on the other
            buildings.
        </p>
        <button
            v-for="mention in pair.direct"
            :key="mention.id"
            type="button"
            class="action secondary"
            :data-located-mention="mention.id"
            @click="emit( 'visit', mentionPath( planet, mention, landed ) )"
        >
            <MapIcon name="book" />
            {{ mention.from.code }} mentions {{ mention.to.code }} · Read passage
            <MapIcon name="next" />
        </button>
        <template v-if="pair.listed">
            <p>
                An Atlas link lists both results for this paper.
                <template v-if="!together.length">The other paper is outside this map.</template>
            </p>
            <button
                v-for="link in together"
                :key="link.id"
                type="button"
                class="action secondary"
                :data-located-link="link.id"
                @click="emit( 'visit', routePath( link, [ center ] ) )"
            >
                {{ link.from }} · {{ link.to }} · {{ relationTypes[ link.type ].label }}
                <MapIcon name="next" />
            </button>
        </template>
        <details v-if="pair.section" class="source-section">
            <summary>Both records refer to section {{ pair.section }}</summary>
            <p v-for="site in [ pair.a, pair.b ]" :key="site.code">
                <strong>{{ site.code }}</strong>
                · {{ site.claim.locator }}
            </p>
        </details>
        <template v-if="pair.shared.length">
            <p>Shared words in the Atlas</p>
            <details v-for="item in pair.shared" :key="item.term" :data-shared-word="item.term">
                <summary>{{ item.term }}</summary>
                <div v-for="quote in sharedPassages( pair, item )" :key="quote.code">
                    <strong>{{ quote.code }} · {{ mentionFields[ quote.field ] || 'Title' }}</strong>
                    <p><MarkedPassage :quote="quote" /></p>
                </div>
            </details>
        </template>
        <p class="subtle">
            Text mentions have the most influence. A shared link, section or term can also bring
            buildings closer. Distance does not show verification or proof.
        </p>
        <template v-if="route">
            <button
                type="button"
                class="action secondary follow-path"
                data-located-path
                @click="emit( 'visit', resultOrbitHref( route ) )"
            >
                <MapIcon name="path" />
                Result path · {{ countLabel( route.steps.length, 'step' ) }}
                <MapIcon name="next" />
            </button>
            <p class="subtle">Follow text mentions and link records in either direction.</p>
        </template>
        <p v-else class="subtle" data-no-path>
            No path of text mentions or result links connects this pair in the current map.
        </p>
    </div>
</template>

<style scoped>
.location-sources {
    border-top: 1px solid var(--star-edge);
    margin-top: 16px;
    padding: 6px 0 0;
    font-size: 14px;
    line-height: 1.5;
    overflow-wrap: anywhere;
}
.location-sources :is(h3, p) {
    margin: 8px 0;
}
.location-sources h3 {
    font-size: 15px;
}
.location-sources button {
    width: 100%;
    padding: 7px 9px;
    margin-bottom: 4px;
    min-height: 36px;
}
.location-sources button svg {
    flex: none;
}
.location-sources .follow-path {
    margin-top: 12px;
}
.follow-path + p.subtle {
    margin-top: 4px;
}
details {
    background: #0b2034;
    margin-bottom: 5px;
    padding: 0 10px;
    border-radius: 4px;
    border: 1px solid #1e3b53;
}
summary {
    padding: 7px 1px;
    min-height: 34px;
    cursor: pointer;
    color: var(--star-accent);
}
details div {
    border-top: 1px solid #234358;
    padding: 8px 0 2px;
}
details strong {
    font: 600 12px var(--star-mono);
    color: var(--star-muted);
}
details p {
    max-width: 100%;
    overflow-x: auto;
}
.location-sources .subtle {
    font-size: 13px;
    margin-block: 12px 2px;
}
</style>
