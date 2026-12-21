<script setup>
import { ref } from 'vue';
import { resultCaption } from '../result-numbers.js';
import { rich, safeExternalUrl } from '../reading.js';
import { relationTypes } from '../paper-relations.js';
import { pathSources } from '../path-reader.js';
import { resultHref } from '../result-search.js';
import { matrixHref } from '../search-location.js';
import {
    comparisonHref,
    galaxyResultHref,
    linkHref,
    mentionHref,
    paperHref,
} from '../router/index.js';
import { mentionFields } from '../galaxy/mentions.js';
import MarkedPassage from '../galaxy/MarkedPassage.vue';
import { hasInteriorExperiment } from '../galaxy/interior.js';
import InteriorExperiment from '../galaxy/InteriorExperiment.vue';
import PathCheck from './PathCheck.vue';

const { path, alternatives } = defineProps( {
    path: Object,
    alternatives: Array,
    highlight: [ String, Object ],
    track: Function,
} );
const emit = defineEmits( [ 'locate-step' ] );
const steps = ref( null );
const experiments = ref( new Set() );
function pairLabel( { from, to } ) {
    return 'Compare ' + from.key + ' and ' + to.key;
}
function inspect( position = 0 ) {
    const stop = steps.value.querySelectorAll( '.result-title' )[ position ];
    stop.focus( { preventScroll: true } );
    stop.scrollIntoView( { block: 'center' } );
}
function readStep( position ) {
    const step = steps.value.querySelectorAll( '.step' )[ position ];
    for ( const record of step.querySelectorAll( '.joint-record' ) ) record.open = true;
    step.querySelector( '.step-number' ).focus( { preventScroll: true } );
    step.scrollIntoView( {
        block: step.offsetHeight + 100 > window.innerHeight ? 'start' : 'center',
    } );
}
defineExpose( { inspect, readStep } );
</script>

<template>
    <section class="path-sources" aria-labelledby="path-sources-title">
        <h2 id="path-sources-title">Reading order</h2>
        <p class="scope">
            Read the steps in either direction. A path does not prove that one result depends on
            another. Each check applies only to the result version shown.
        </p>
        <ol ref="steps">
            <li
                v-for="( { site, key, planet }, i ) in path.nodes"
                :key="key"
                :aria-current="i === path.stop ? 'step' : undefined"
            >
                <div
                    class="source-stop"
                    :data-path-result="key"
                    :data-status="site.status"
                    :class="{ highlighted: highlight === key }"
                    v-on="track( key )"
                >
                    <div class="source-code">
                        <b>{{ planet.id }} {{ site.code }}</b>
                        <span>{{ resultCaption( site ) }}</span>
                        <a
                            :href="matrixHref( site )"
                            :aria-label="'Locate ' + key + ' in the result matrix'"
                        >
                            Matrix
                        </a>
                        <a
                            :href="
                                galaxyResultHref(
                                    'result-path',
                                    path.start.site,
                                    path.end.site,
                                    path.option,
                                    i,
                                )
                            "
                            :aria-label="'View ' + key + ' in orbit on this path'"
                        >
                            Orbit
                        </a>
                    </div>
                    <a
                        class="result-title"
                        :href="resultHref( site )"
                        v-html="rich( site.claim.title )"
                    ></a>
                    <a
                        v-if="planet !== path.nodes[ i - 1 ]?.planet"
                        class="source-paper"
                        :href="paperHref( planet.id )"
                    >
                        {{ planet.paper.shortTitle }} · {{ planet.paper.year }}
                    </a>
                    <PathCheck :site="site" />
                    <details
                        v-if="hasInteriorExperiment( site )"
                        class="path-experiment"
                        @toggle="$event.currentTarget.open && experiments.add( key )"
                    >
                        <summary>Run the interior experiment</summary>
                        <InteriorExperiment v-if="experiments.has( key )" :site="site" inline />
                    </details>
                    <a
                        v-for="choice in alternatives.filter( ( item ) => item.stop === i )"
                        :key="choice.row.key"
                        class="compare-branch"
                        :href="comparisonHref( site, choice.row.site )"
                    >
                        Compare with {{ choice.row.planet.id }} {{ choice.row.site.code }} on path
                        {{ choice.option }} →
                    </a>
                </div>
                <div
                    v-if="path.steps[ i ]"
                    class="step"
                    :class="{
                        highlighted: highlight === path.steps[ i ].records[ 0 ],
                        cross: !path.steps[ i ].records[ 0 ].mention,
                    }"
                    :data-step-number="i + 1"
                    v-on="track( path.steps[ i ].records[ 0 ] )"
                >
                    <div class="step-heading">
                        <button
                            type="button"
                            class="step-number"
                            :aria-label="'Step ' + ( i + 1 ) + ' · Locate on the diagram'"
                            title="Locate this step on the diagram"
                            @click="emit( 'locate-step', i )"
                        >
                            Step {{ i + 1 }} ↑
                        </button>
                        <span v-if="path.steps[ i ].records[ 0 ].mention">Atlas text</span>
                        <a
                            v-else
                            :href="galaxyResultHref( 'linked', site, path.nodes[ i + 1 ].site )"
                            :aria-label="
                                'See the cross-paper link for step ' + ( i + 1 ) + ' in Galaxy'
                            "
                        >
                            Cross-paper link
                            <span aria-hidden="true">↗</span>
                        </a>
                        <a
                            class="compare-step"
                            :href="comparisonHref( site, path.steps[ i ].to.site )"
                            :aria-label="pairLabel( path.steps[ i ] )"
                            :title="pairLabel( path.steps[ i ] )"
                        >
                            Compare
                        </a>
                    </div>
                    <template
                        v-for="( { mention, link }, j ) in path.steps[ i ].records"
                        :key="mention?.id || link.id"
                    >
                        <div v-if="mention" class="mention">
                            <a
                                :href="mentionHref( mention.from, mention.to )"
                                :title="'Read this mention on ' + planet.id + ' in Galaxy'"
                            >
                                {{ planet.id }} · {{ mention.from.code }} mentions
                                {{ mention.to.code }}
                            </a>
                            <p v-for="( quote, k ) in mention.quotes" :key="k">
                                <strong>{{ mentionFields[ quote.key ] }} ·</strong>
                                <MarkedPassage :quote="quote" />
                            </p>
                        </div>
                        <details v-else class="joint-record">
                            <summary>
                                <b>{{ relationTypes[ link.type ].label }}</b>
                                <span v-html="rich( link.label )"></span>
                            </summary>
                            <p class="record-kind">
                                {{
                                    link.basis === 'source_explicit'
                                        ? 'The source states this connection.'
                                        : 'Atlas comparison of the two papers.'
                                }}
                            </p>
                            <p v-html="rich( link.detail )"></p>
                            <p
                                v-for="( source, k ) in pathSources( path.steps[ i ].records[ j ] )"
                                :key="k"
                            >
                                <strong>{{ source.paperId }} {{ source.code }} ·</strong>
                                <a
                                    v-if="safeExternalUrl( source.url )"
                                    :href="safeExternalUrl( source.url )"
                                    target="_blank"
                                    rel="noopener"
                                >
                                    {{ source.locator }}
                                    <span aria-hidden="true">↗</span>
                                </a>
                                <span v-else>{{ source.locator }}</span>
                            </p>
                            <a :href="linkHref( link.id )">Read the full record</a>
                        </details>
                    </template>
                </div>
            </li>
        </ol>
    </section>
</template>

<style scoped>
.path-sources {
    font-size: 14px;
    line-height: 1.46;
}
.path-sources h2 {
    margin-bottom: 6px;
}
.scope {
    margin: 0 0 13px;
    color: var(--muted);
}
ol {
    list-style: none;
    margin: 0;
    padding: 0;
}
.source-stop {
    scroll-margin-top: calc(var(--bar-height) + 12px);
    border: 1px solid #c5d6cc;
    border-left: 3px solid var(--green);
    border-radius: 6px;
    padding: 10px 14px;
    background: #fff;
}
[aria-current='step'] .source-stop {
    border-left-color: #bd7d20;
    background: #fffaf1;
}
.source-stop.highlighted,
.source-stop:focus-within {
    background: #f4faf5;
    box-shadow: 0 0 0 2px #cb8c34;
}
.source-code,
.step-heading {
    display: flex;
    align-items: center;
    gap: 0 10px;
    flex-wrap: wrap;
    font-size: 13px;
    color: var(--muted);
}
.source-code b {
    font:
        650 14px ui-monospace,
        monospace;
    color: var(--green);
}
.source-code a:first-of-type {
    margin-left: auto;
}
.source-code a,
.step-heading a,
.step-heading span,
.mention a {
    display: inline-block;
    padding-block: 3px;
}
.result-title {
    display: block;
    min-height: 28px;
    text-decoration: none;
    color: #1c312b;
    font-weight: 600;
    font-size: 15px;
    padding-block: 3px;
    margin-bottom: 3px;
}
.source-paper {
    display: block;
    width: fit-content;
    min-height: 25px;
    font-size: 13px;
    margin-bottom: 4px;
}
.path-experiment {
    margin-top: 8px;
    border-top: 1px solid var(--line);
}
.path-experiment > summary {
    padding: 10px 0 2px;
    font-weight: 600;
    color: var(--green);
    cursor: pointer;
}
.compare-branch {
    display: block;
    width: fit-content;
    margin-top: 5px;
    padding: 4px 0;
    font-size: 13px;
    font-weight: 600;
}
.result-title:hover {
    text-decoration: underline;
}
.step {
    --step-color: #285743;
    margin-left: 18px;
    padding: 12px 0 14px 18px;
    border-left: 2px solid #b2c8bc;
    scroll-margin-block: calc(var(--bar-height) + 16px) 14px;
}
.step.cross {
    --step-color: #88500f;
}
.step.highlighted {
    --step-color: #1d557e;
    border-left-color: #246590;
    background: linear-gradient(90deg, #edf5fb, transparent);
}
.step-heading {
    position: relative;
}
.step-heading::before {
    content: '';
    position: absolute;
    width: 8px;
    height: 8px;
    border-radius: 50%;
    left: -25px;
    background: white;
    border: 2px solid var(--step-color);
}
.step-number {
    border: 0;
    padding: 4px 0;
    min-height: 30px;
    background: none;
    color: var(--step-color);
    font: inherit;
    font-weight: 650;
}
.step-number:hover {
    text-decoration: underline;
}
.step-heading .compare-step {
    margin-left: auto;
}
.step.highlighted .step-heading::before {
    background: var(--step-color);
}
.step p {
    margin: 4px 0;
}
.mention {
    margin-top: 3px;
}
.mention > a {
    font-weight: 600;
}
.mention :deep(mark) {
    color: #683d0c;
    background: #ffecb6;
    padding: 0 2px;
    border-radius: 2px;
}
.step p strong {
    font-size: 13px;
    color: var(--muted);
    margin-inline-end: 0.25em;
}
.record-kind {
    font-size: 13px;
    color: var(--muted);
}
.joint-record {
    margin-top: 6px;
    font-size: 14px;
}
.joint-record + .joint-record {
    border-top: 1px solid var(--line);
    padding-top: 6px;
}
.joint-record summary {
    padding-block: 2px;
    color: #774712;
}
.joint-record summary span {
    display: block;
    color: var(--atlas-ink);
}
.joint-record[open] summary {
    padding-bottom: 6px;
}
.joint-record > a {
    display: inline-block;
    margin: 5px 0;
}
@media (max-width: 600px) {
    .step {
        margin-left: 10px;
    }
    .source-code {
        gap: 0 8px;
    }
    .source-code a {
        padding-block: 6px;
    }
}
</style>
