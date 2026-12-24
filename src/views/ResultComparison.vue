<script setup>
import { inject } from 'vue';
import LeanReference from '../components/LeanReference.vue';
import BriefActions from '../components/BriefActions.vue';
import ConnectionList from '../components/ConnectionList.vue';
import ExternalChecks from '../components/ExternalChecks.vue';
import { confidenceLabels } from '../contributions.js';
import {
    evidenceLink,
    rich,
    reviewOutcome,
    reviewSupport,
    sourceReference,
    sourceStatus,
} from '../reading.js';
import { comparisonBrief } from '../research-tools.js';
import { resultHref, resultRowsKey } from '../result-search.js';
import { pathBetween, pathAddress, readingGraph } from '../path-reader.js';
import { relationTypes } from '../paper-relations.js';
import { comparisonGalaxyHref } from '../router/index.js';

const { page, index } = defineProps( { page: Object, index: Object } );
const { results, links } = page;
const galaxy = results && comparisonGalaxyHref( ...results );
const local = results && results[ 0 ].paper.id === results[ 1 ].paper.id;
const catalog = inject( resultRowsKey );
const path = results && pathBetween( readingGraph( catalog.value ), ...results );
const direct = path?.steps.length === 1 ? path.steps[ 0 ].records : [];
const brief = results && comparisonBrief( page, location.origin + location.pathname );
const sections = {
    statements: 'Statements',
    assumptions: 'Assumptions and scope',
    assessments: 'Atlas assessments and evidence',
    sources: 'Sources',
};
function reference( { paper, claim, section, code, numbering } ) {
    return [
        paper.id + '/' + code,
        section === 'theory' ? 'Theory' : 'Numerical',
        numbering.caption,
        'v' + claim.version,
    ]
        .filter( Boolean )
        .join( ' · ' );
}
</script>

<template>
    <article class="comparison">
        <header>
            <div>
                <h1 tabindex="-1">{{ page.title }}</h1>
                <a v-if="galaxy" class="comparison-map" :href="galaxy">
                    {{
                        local ? 'View both buildings on ' + results[ 0 ].paper.id : 'Compare planets'
                    }}
                    in Galaxy
                    <span aria-hidden="true">→</span>
                </a>
            </div>
            <BriefActions v-if="brief" :brief="brief" comparison />
        </header>
        <p v-if="!results">
            This link needs two distinct results in the current Atlas.
            <a href="#results">Choose two results</a>
            to start a new comparison.
        </p>
        <template v-else>
            <div class="pair">
                <div v-for="row in results" :key="resultHref( row )" class="result-heading">
                    <strong>{{ reference( row ) }}</strong>
                    <h2>
                        <a :href="resultHref( row )" v-html="rich( row.claim.title )"></a>
                    </h2>
                    <p>{{ row.paper.shortTitle }} · {{ row.paper.year }}</p>
                    <span class="confidence" :data-status="row.status">
                        {{ confidenceLabels[ row.status ] }}
                    </span>
                </div>
            </div>
            <div class="result-connection">
                <template v-if="path">
                    <strong v-if="!direct.length">
                        Indirect connection · {{ path.steps.length }} steps
                    </strong>
                    <template v-for="record in direct" :key="record.mention?.id || record.link.id">
                        <strong v-if="record.mention">
                            {{ record.mention.from.code }} mentions {{ record.mention.to.code }}
                        </strong>
                        <strong v-else>{{ relationTypes[ record.link.type ].label }}</strong>
                    </template>
                    <a :href="pathAddress( path )">
                        Read
                        {{
                            path.count > 1
                                ? 'the ' + path.count + ' shortest paths'
                                : 'the result path'
                        }}
                        →
                    </a>
                </template>
                <template v-else>
                    No recorded path connects these result versions.
                    <span v-if="links.length">The connections below apply to the papers.</span>
                </template>
            </div>
            <section v-for="( name, field ) in sections" :key="field">
                <h2>{{ name }}</h2>
                <div class="pair">
                    <div v-for="( row, i ) in results" :key="resultHref( row )">
                        <strong class="row-label">{{ reference( row ) }}</strong>
                        <template v-if="field === 'statements'">
                            <small v-html="sourceStatus( row.claim )"></small>
                            <p v-html="rich( row.claim.statement )"></p>
                            <template v-for="review in row.reviews" :key="review.id">
                                <div v-if="review.correction" class="correction">
                                    <strong>Proposed Atlas correction</strong>
                                    <p v-html="rich( review.correction.statement )"></p>
                                    <template v-if="review.correction.assumptions.length">
                                        <strong>Changed assumptions</strong>
                                        <ul>
                                            <li
                                                v-for="condition in review.correction.assumptions"
                                                :key="condition"
                                                v-html="rich( condition )"
                                            ></li>
                                        </ul>
                                    </template>
                                    <details>
                                        <summary>Reasoning and AI check</summary>
                                        <p v-html="rich( review.correction.reasoning )"></p>
                                        <p v-html="rich( review.correction.check )"></p>
                                    </details>
                                </div>
                            </template>
                        </template>
                        <template v-else-if="field === 'assumptions'">
                            <ul v-if="row.claim.assumptions.length">
                                <li
                                    v-for="condition in row.claim.assumptions"
                                    :key="condition"
                                    v-html="rich( condition )"
                                ></li>
                            </ul>
                            <p v-html="rich( row.claim.scope )"></p>
                            <details v-if="row.claim.notation?.length">
                                <summary>Notation</summary>
                                <ul>
                                    <li
                                        v-for="term in row.claim.notation"
                                        :key="term"
                                        v-html="rich( term )"
                                    ></li>
                                </ul>
                            </details>
                        </template>
                        <template v-else-if="field === 'assessments'">
                            <LeanReference v-if="row.section === 'theory'" :record="row.lean" />
                            <p v-if="!row.reviews.length && !row.evidence.length">
                                No separate reviews or earlier evidence recorded for this result
                                version.
                            </p>
                            <div v-for="review in row.reviews" :key="review.id">
                                <strong>
                                    {{
                                        review.correction ? 'Original assessment' : review.reviewer
                                    }}
                                    · {{ reviewOutcome( review ) }}
                                </strong>
                                <p v-html="rich( review.notes )"></p>
                                <small v-html="rich( review.scope )"></small>
                                <div
                                    v-if="review.calculation || review.sourceUrl"
                                    v-html="reviewSupport( review )"
                                ></div>
                            </div>
                            <div v-for="item in row.evidence" :key="item.id">
                                <strong>{{ item.summary }}</strong>
                                <p v-html="rich( item.scope )"></p>
                                <span v-html="evidenceLink( item.url, item.kind )"></span>
                            </div>
                        </template>
                        <template v-else>
                            <strong>{{ row.paper.title }}</strong>
                            <p>{{ row.paper.authors.join( ', ' ) }} ({{ row.paper.year }})</p>
                            <small>Atlas result · {{ row.claim.id }}</small>
                            <p>{{ row.claim.sourceVersion }}</p>
                            <p>{{ row.claim.locator }}</p>
                            <span v-html="sourceReference( row.claim )"></span>
                            <ExternalChecks
                                v-if="
                                    row.external.length &&
                                    ( !i || row.paper.id !== results[ 0 ].paper.id )
                                "
                                :paper="row.paper"
                                :checks="row.external"
                                :sources="index.sources"
                            />
                        </template>
                    </div>
                </div>
            </section>
            <section v-if="links.length">
                <h2>Connections between the papers</h2>
                <ConnectionList :links="links" :items="index.items" />
            </section>
        </template>
    </article>
</template>

<style scoped>
.comparison {
    max-width: 1160px;
    margin-inline: auto;
    font-size: 15px;
}
.comparison > header {
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    justify-content: space-between;
    gap: 12px 20px;
    margin-bottom: 28px;
}
.comparison h1 {
    margin: 0;
}
.comparison-map {
    display: inline-block;
    margin-top: 5px;
    padding-block: 5px;
    font-size: 14px;
    font-weight: 600;
}
.result-connection {
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    gap: 5px 14px;
    padding: 12px 0;
    font-size: 14px;
    color: var(--muted);
}
.result-connection a {
    margin-left: auto;
    padding-block: 5px;
    font-weight: 600;
}
.pair {
    display: grid;
    grid-template-columns: repeat(2, minmax(0, 1fr));
    gap: clamp(24px, 4vw, 60px);
}
.result-heading {
    padding: 16px 20px;
    border-top: 3px solid var(--green);
    background: #f1f7f4;
}
.result-heading + .result-heading {
    border-color: var(--blue);
    background: #f2f6fa;
}
.result-heading h2 {
    margin: 5px 0;
    font-size: clamp(20px, 1.9vw, 25px);
}
.result-heading a {
    color: inherit;
    text-decoration: none;
}
.result-heading a:hover {
    text-decoration: underline;
}
.row-label,
.result-heading strong,
small {
    font-size: 13px;
    color: var(--muted);
}
.row-label {
    display: block;
    margin-bottom: 8px;
}
.confidence {
    display: inline-flex;
    align-items: center;
    gap: 7px;
    margin-top: 6px;
    font-size: 14px;
}
.confidence::before {
    content: '';
    width: 13px;
    height: 11px;
    border: 1px solid #aab9b3;
    border-radius: 3px;
    background: var(--cell);
}
section {
    margin-top: 24px;
    padding-top: 20px;
    border-top: 1px solid var(--line);
}
section h2 {
    font-size: 24px;
}
.correction {
    border-left: 3px solid #80b59a;
    background: #f1f7f4;
    padding: 12px 16px;
    margin-top: 14px;
}
p,
ul {
    margin: 6px 0;
}
ul {
    padding-inline-start: 20px;
}
li + li,
details,
.pair > div > div + div {
    margin-top: 10px;
}
@media (max-width: 700px) {
    .pair {
        grid-template-columns: minmax(0, 1fr);
        gap: 16px;
    }
    .result-heading {
        padding: 12px 14px;
    }
    .row-label {
        color: var(--green);
    }
    .pair > div + div .row-label {
        color: var(--blue);
    }
}
</style>
