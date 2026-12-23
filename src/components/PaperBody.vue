<script setup>
import ContributionMatrix from './ContributionMatrix.vue';
import PaperMatches from './PaperMatches.vue';
import { paperGroupName } from '../paper-groups.js';
import { galaxyHref, paperHref } from '../router/index.js';
import { paperText } from '../paper-relations.js';
import { rich, safeExternalUrl } from '../reading.js';

const { page, index, prefix } = defineProps( {
    page: Object,
    index: Object,
    prefix: { type: String, default: '' },
} );
const emit = defineEmits( [ 'select' ] );
const { paper, claimId, theory, numerical } = page;
const { items } = index;
const group = paperGroupName( paper );
const selectedSection =
    page.claimSection || ( theory.some( ( row ) => row.claim.id === claimId ) ? 'theory' : 'numerical' );
</script>

<template>
    <header :id="prefix + 'overview'">
        <div class="article-kicker">
            <span>{{ paper.id }} · {{ group }}</span>
            {{ paper.year }} · {{ paper.tier === 'core' ? 'Core paper' : 'Related paper' }}
            <a v-if="prefix" :href="paperHref( paper.id )">Open paper</a>
            <a v-else :href="galaxyHref( 'paper', paper.id )">View planet in Galaxy</a>
        </div>
        <h1 :id="prefix ? prefix + 'title' : undefined" tabindex="-1">{{ paper.title }}</h1>
        <p class="byline">{{ paper.authors.join( ' · ' ) }}</p>
    </header>
    <div class="paper-reading">
        <PaperMatches v-if="page.mapMatches" :rows="page.mapMatches" :filters="page.mapFilters" />
        <div class="paper-conclusion">
            <strong>{{ paper.conclusion ? 'Main conclusion' : 'Overview' }}</strong>
            <p v-html="rich( paper.conclusion || paper.summary )"></p>
        </div>
        <details class="article-disclosure">
            <summary>Reading guide and source details</summary>
            <p v-if="paper.conclusion" v-html="rich( paper.summary )"></p>
            <ul v-if="paper.priorities?.length">
                <li
                    v-for="priority in paper.priorities"
                    :key="priority"
                    v-html="rich( paperText( priority, items ) )"
                ></li>
            </ul>
            <p
                v-for="step in paper.readingGuide"
                :key="step"
                v-html="rich( paperText( step, items ) )"
            ></p>
            <p>{{ paper.versionLabel || paper.versionYear }}</p>
            <p v-if="paper.extractionNote" v-html="rich( paper.extractionNote )"></p>
            <p v-if="paper.citationCount != null">
                <a :href="safeExternalUrl( paper.citationSource )" target="_blank" rel="noopener">
                    Crossref
                </a>
                listed {{ paper.citationCount }} citations on
                {{ paper.citationCheckedAt.slice( 0, 10 ) }}.
            </p>
        </details>
        <ContributionMatrix
            :prefix="prefix"
            @select="emit( 'select', $event, 'theory' )"
            section="theory"
            :results="theory"
            :initial-id="selectedSection === 'theory' ? claimId : undefined"
        />
        <ContributionMatrix
            :prefix="prefix"
            @select="emit( 'select', $event, 'numerical' )"
            section="numerical"
            :results="numerical"
            :initial-id="selectedSection === 'numerical' ? claimId : undefined"
        />
    </div>
</template>
