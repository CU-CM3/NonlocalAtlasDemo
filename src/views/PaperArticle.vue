<script setup>
import { paperGroupName } from '../paper-groups.js';
import { paperText } from '../paper-relations.js';
import { rich, safeExternalUrl } from '../reading.js';
import ContributionMatrix from '../components/ContributionMatrix.vue';
import ConnectionList from '../components/ConnectionList.vue';

const { page, index } = defineProps( { page: Object, index: Object } );
const { paper, claimId, theory, numerical, incoming, outgoing, related, bibliography } = page;
const group = paperGroupName( paper );
const { items } = index;
const totalsSource = safeExternalUrl( bibliography.url );
const sections = {
    overview: 'Overview',
    theory: 'Theory',
    numerical: 'Numerical results',
    citations: 'Citations',
};

function jump( id ) {
    const section = document.getElementById( id );
    section.querySelector( 'h1, h2' ).focus( { preventScroll: true } );
    section.scrollIntoView();
}
</script>

<template>
    <aside class="paper-contents">
        <nav aria-label="On this page">
            <strong>On this page</strong>
            <button v-for="( title, id, i ) in sections" :key="id" type="button" @click="jump( id )">
                <span>0{{ i + 1 }}</span>
                {{ title }}
            </button>
        </nav>
        <div class="confidence-key">
            <strong>Confidence</strong>
            <ul>
                <li>
                    <i data-status="unchecked"></i>
                    Unchecked
                </li>
                <li>
                    <i data-status="inconclusive"></i>
                    Inconclusive
                </li>
                <li>
                    <i data-status="concern"></i>
                    Less likely correct
                </li>
                <li>
                    <i data-status="positive"></i>
                    Possibly correct
                </li>
                <li>
                    <i data-status="fixed"></i>
                    Possibly correct after fix
                </li>
                <li>
                    <i data-status="expert"></i>
                    Expert approved
                </li>
                <li>
                    <i data-status="lean"></i>
                    Lean verified
                    <small>Theory</small>
                </li>
                <li>
                    <i data-status="reproducible"></i>
                    Reproducible
                    <small>Numerical</small>
                </li>
            </ul>
        </div>
    </aside>
    <article class="paper-article" :data-tone="index.tones.get( group )">
        <header id="overview">
            <div class="article-kicker">
                <span>{{ group }}</span>
                {{ paper.year }} · {{ paper.tier === 'core' ? 'Core paper' : 'Related paper' }}
            </div>
            <h1 tabindex="-1">{{ paper.title }}</h1>
            <p class="byline">{{ paper.authors.join( ' · ' ) }}</p>
        </header>
        <div class="paper-reading">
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
            <ContributionMatrix section="theory" :results="theory" :initial-id="claimId" />
            <ContributionMatrix
                section="numerical"
                :results="numerical"
                :initial-id="theory.some( ( row ) => row.claim.id === claimId ) ? undefined : claimId"
            />
        </div>
        <aside class="paper-context" aria-label="Publication and citations">
            <section class="publication">
                <h2>Publication</h2>
                <p v-if="paper.journal">{{ paper.journal }}</p>
                <a
                    class="paper-doi"
                    :href="safeExternalUrl( paper.url )"
                    target="_blank"
                    rel="noopener"
                >
                    DOI {{ paper.doi }}
                    <span aria-hidden="true">↗</span>
                </a>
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
                    <p v-if="!incoming.length">
                        The map records no incoming citations for this paper.
                    </p>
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
                    <p v-if="bibliography.total == null">
                        The total number of references is unknown.
                    </p>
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
                            {{
                                bibliography.crossref ? 'View Crossref record' : 'View bibliography'
                            }}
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
    </article>
</template>
