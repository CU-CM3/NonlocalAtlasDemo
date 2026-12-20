<script setup>
import { onActivated, ref } from 'vue';
import ArticleBar from '../components/ArticleBar.vue';
import PaperReader from './PaperReader.vue';
import PaperArticle from './PaperArticle.vue';
import ResultComparison from './ResultComparison.vue';
import ConnectionList from '../components/ConnectionList.vue';
import { auditCards } from '../item-inspector.js';
import { galaxyHref, paperHref, readerHref } from '../router/index.js';
import { rich, safeExternalUrl } from '../reading.js';
import { relationTypes, importanceText, paperText } from '../paper-relations.js';

const { data, page, index, origin } = defineProps( {
    data: Object,
    page: Object,
    index: Object,
    origin: String,
} );
const emit = defineEmits( [ 'open', 'return' ] );
const { items } = index;
const { link, endpoints, supporting, parallel, checks } = page;
const type = link && relationTypes[ link.type ];
const root = ref( null );
const reader = ref( null );
let position;

function resultLabel( id ) {
    const { number, title } = items.get( id );
    return number && number !== 'Contribution' ? number : title;
}

function followLink( event ) {
    const anchor = event.target.closest( 'a[href^="#"]' );
    if ( !anchor || event.button || event.altKey || event.ctrlKey || event.metaKey || event.shiftKey )
        return;
    event.preventDefault();
    emit( 'open', anchor.hash );
}

function remember() {
    if ( reader.value ) return reader.value.remember();
    position = { y: window.scrollY, target: document.activeElement };
}
defineExpose( { remember } );

onActivated( () => {
    if ( page.kind === 'reader' ) return;
    const heading = root.value.querySelector( 'h1' );
    const brief = root.value.querySelector( '.research-tools[open] > summary' );
    if ( !position && brief ) {
        brief.focus( { preventScroll: true } );
        brief.scrollIntoView( { block: 'center' } );
        return;
    }
    const selected = root.value.querySelector( '.result-cell[aria-expanded="true"]' );
    const target = position?.target;
    if ( target && root.value.contains( target ) ) target.focus( { preventScroll: true } );
    else ( selected || heading ).focus( { preventScroll: true } );
    if ( !position && selected ) selected.closest( 'section' ).scrollIntoView();
    else window.scrollTo( 0, position?.y ?? 0 );
} );
</script>

<template>
    <div class="atlas-page" ref="root" @click="followLink">
        <PaperReader
            v-if="page.kind === 'reader'"
            ref="reader"
            :start="page.start"
            :data="data"
            :index="index"
            :origin="origin"
            @return="emit( 'return' )"
        />
        <template v-else>
            <ArticleBar
                :origin="origin"
                :previous="page.previous"
                :title="data.title"
                @return="emit( 'return' )"
            >
                <a v-if="page.paper" class="read-all" :href="readerHref( page.paper.id )">
                    <svg viewBox="0 0 24 24" aria-hidden="true">
                        <path
                            d="M12 6C9 4 6 4 2 5v14c4-1 7-1 10 1 3-2 6-2 10-1V5c-4-1-7-1-10 1Zm0 0v14"
                        />
                    </svg>
                    Read all papers
                </a>
            </ArticleBar>
            <main class="article-layout" :class="{ 'with-contents': page.paper }">
                <PaperArticle v-if="page.paper" :page="page" :index="index" />
                <ResultComparison
                    v-else-if="page.kind === 'comparison'"
                    :page="page"
                    :index="index"
                />
                <article v-else-if="link" class="connection-article">
                    <div class="article-kicker">
                        <span :style="{ '--area-accent': type.color }">{{ type.label }}</span>
                        {{ importanceText( link ) }}
                        <a :href="galaxyHref( 'link', link.id )">View link in Galaxy</a>
                    </div>
                    <h1 tabindex="-1">{{ page.title }}</h1>
                    <p v-if="!type.directed" class="link-explanation">{{ type.description }}</p>
                    <div class="endpoints">
                        <a
                            v-for="( paper, i ) in endpoints"
                            :key="paper.id"
                            :href="paperHref( paper.id )"
                        >
                            <small v-if="!type.directed">Paper {{ i + 1 }}</small>
                            <small v-else-if="link.type === 'citation'">
                                {{ i ? 'To · Cited paper' : 'From · Citing paper' }}
                            </small>
                            <small v-else>
                                {{ i ? 'To · Source paper' : 'From · Paper using the framework' }}
                            </small>
                            <strong>{{ paper.title }}</strong>
                            <span>{{ paper.authors.join( ', ' ) }} · {{ paper.year }}</span>
                            <span
                                v-if="link.type === 'citation'"
                                v-html="
                                    rich(
                                        paperText(
                                            i === 1 && paper.role ? paper.role : paper.summary,
                                            items,
                                        ),
                                    )
                                "
                            ></span>
                        </a>
                    </div>
                    <h2>{{ paperText( link.label, items ) }}</h2>
                    <p v-html="rich( paperText( link.detail, items ) )"></p>
                    <p v-html="rich( paperText( link.importanceReason, items ) )"></p>
                    <h2>Sources</h2>
                    <p v-if="link.type !== 'citation'" class="source-basis">
                        {{
                            link.basis === 'source_explicit'
                                ? 'The source states this connection.'
                                : 'The atlas compares the two papers.'
                        }}
                    </p>
                    <ul class="link-sources">
                        <li v-for="( source, i ) in link.sources" :key="i">
                            <a :href="safeExternalUrl( source.url )" target="_blank" rel="noopener">
                                {{ items.get( source.paperId ).shortTitle }} · {{ source.locator }} ↗
                            </a>
                            <a
                                v-for="id in source.claimIds"
                                :key="id"
                                :href="paperHref( source.paperId, id )"
                            >
                                {{ resultLabel( id ) }}
                            </a>
                        </li>
                    </ul>
                    <details v-if="checks.length" class="article-disclosure">
                        <summary>Bibliography checks ({{ checks.length }})</summary>
                        <div v-html="auditCards( checks, items )"></div>
                    </details>
                    <template v-if="supporting.length">
                        <h2>Supporting citations</h2>
                        <ConnectionList :links="supporting" :items="items" />
                    </template>
                    <template v-if="parallel.length">
                        <h2>Other links between these papers</h2>
                        <ConnectionList :links="parallel" :items="items" />
                    </template>
                </article>
                <article v-else class="connection-article">
                    <div class="article-kicker">
                        {{ page.count }} {{ page.count === 1 ? 'link' : 'links' }} between groups
                        {{ page.filtered ? '· Filtered view' : '' }}
                    </div>
                    <h1 tabindex="-1">{{ page.title }}</h1>
                    <div class="group-pair">
                        <span
                            v-for="name in [ page.first, page.second ]"
                            :key="name"
                            :data-tone="index.tones.get( name )"
                        >
                            {{ name }}
                        </span>
                    </div>
                    <p class="group-intro" v-html="rich( page.summary )"></p>
                    <h2>Supporting links</h2>
                    <ConnectionList :links="page.examples" :items="items" />
                    <template v-if="page.others.length">
                        <h2>Other links between these groups</h2>
                        <ConnectionList :links="page.others" :items="items" />
                    </template>
                </article>
            </main>
        </template>
    </div>
</template>
