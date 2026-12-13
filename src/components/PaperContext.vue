<script setup>
import ConnectionList from './ConnectionList.vue';
import ResearchTools from './ResearchTools.vue';
import { downloadBibliography } from '../download.js';
import { safeExternalUrl } from '../reading.js';
import { locateHref } from '../router/index.js';

const { page, index, selection } = defineProps( {
    page: Object,
    index: Object,
    selection: Object,
} );
const { paper, incoming, outgoing, related, bibliography } = page;
const { items } = index;
const external = index.checksFor( paper );
const totalsSource = safeExternalUrl( bibliography.url );
</script>

<template>
    <aside class="paper-context" aria-label="Publication, research tools and citations">
        <section class="publication">
            <h2>Publication</h2>
            <p v-if="paper.journal">{{ paper.journal }}</p>
            <a class="paper-doi" :href="safeExternalUrl( paper.url )" target="_blank" rel="noopener">
                DOI {{ paper.doi }}
                <span aria-hidden="true">↗</span>
            </a>
            <div class="paper-links">
                <a class="paper-locate" :href="locateHref( paper.id )">Locate on map</a>
                <button type="button" class="paper-bibtex" @click="downloadBibliography( [ paper ] )">
                    Download BibTeX
                </button>
            </div>
            <a
                class="paper-source"
                :href="safeExternalUrl( paper.versionUrl || paper.source )"
                target="_blank"
                rel="noopener"
            >
                <svg viewBox="0 0 24 24" aria-hidden="true">
                    <path d="M14 3H5v18h14V8l-5-5Zm0 0v5h5M9 12h6m-6 4h4" />
                </svg>
                Open selected version
                <span aria-hidden="true">↗</span>
            </a>
        </section>
        <ResearchTools :page="page" :index="index" :external="external" :selection="selection" />
        <section id="citations">
            <h2 tabindex="-1">Citations on the map</h2>
            <details class="citation-block" data-direction="incoming">
                <summary>
                    <svg viewBox="0 0 24 24" aria-hidden="true">
                        <path d="M5 5l14 14M7 19h12V7" />
                    </svg>
                    Incoming citations
                    <b>{{ incoming.length }}</b>
                </summary>
                <p v-if="!incoming.length">The map records no incoming citations for this paper.</p>
                <ConnectionList v-else :links="incoming" :items="items" :paper-id="paper.id" />
            </details>
            <details class="citation-block" data-direction="outgoing">
                <summary>
                    <svg viewBox="0 0 24 24" aria-hidden="true">
                        <path d="M5 19 19 5M7 5h12v12" />
                    </svg>
                    Outgoing references
                    <b>
                        {{ outgoing.length }}
                        <span>/ {{ bibliography.total ?? '?' }}</span>
                    </b>
                </summary>
                <p v-if="bibliography.total == null">The total number of references is unknown.</p>
                <p v-else>
                    <template v-if="bibliography.crossref">
                        The map shows {{ outgoing.length }} citations. Crossref lists
                        {{ bibliography.total }} references and can omit entries.
                    </template>
                    <template v-else>
                        The map includes {{ outgoing.length }} of the
                        {{ bibliography.total }} recorded references.
                    </template>
                    <a v-if="totalsSource" :href="totalsSource" target="_blank" rel="noopener">
                        {{ bibliography.crossref ? 'View Crossref record' : 'View bibliography' }}
                        ↗
                    </a>
                </p>
                <ConnectionList :links="outgoing" :items="items" :paper-id="paper.id" />
            </details>
            <details v-if="related.length" class="citation-block" data-direction="related">
                <summary>
                    <svg viewBox="0 0 24 24" aria-hidden="true">
                        <path
                            d="M10 13a4 4 0 0 0 6 0l4-4a4 4 0 0 0-6-6l-2 2m2 6a4 4 0 0 0-6 0l-4 4a4 4 0 0 0 6 6l2-2"
                        />
                    </svg>
                    Other connections
                    <b>{{ related.length }}</b>
                </summary>
                <ConnectionList :links="related" :items="items" />
            </details>
        </section>
    </aside>
</template>
