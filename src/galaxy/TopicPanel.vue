<script setup>
import { computed } from 'vue';
import { countLabel } from './atlas.js';
import { comparePath, planetPath, topicPath, publicationPath } from './location.js';
import { publicationFilters } from './publicationFilters.js';
import { sharedTopics, topicFields } from './topics.js';
import MarkedPassage from './MarkedPassage.vue';
import MapIcon from './MapIcon.vue';
import RouteList from './RouteList.vue';

const { atlas, topic, enabled, links, showLinks } = defineProps( {
    atlas: Object,
    topic: Object,
    enabled: Set,
    links: Array,
    showLinks: Boolean,
} );
const emit = defineEmits( [ 'visit', 'links', 'preview' ] );
const options = computed( () => sharedTopics( atlas ).options );
const timeline = computed( () => publicationFilters( atlas ).byKey.get( 'topic/' + topic.id ) );
const sections = computed( () =>
    [
        { name: 'Across systems', items: options.value.filter( ( item ) => item.groups.length > 1 ) },
        {
            name: 'Within one system',
            items: options.value.filter( ( item ) => item.groups.length === 1 ),
        },
    ].filter( ( row ) => row.items.length ),
);
const selection = computed( () => topic.rows.map( ( row ) => row.planet.id ) );
function change( event ) {
    const item = options.value.find( ( row ) => row.id === event.target.value );
    emit( 'visit', topicPath( item, enabled ) );
}
</script>

<template>
    <section class="shared-topic">
        <div class="topic-picker">
            <h2>
                {{ topic.label }}
                <MapIcon name="collapse" />
            </h2>
            <select aria-label="Shared topic" :value="topic.id" @change="change">
                <optgroup v-for="section in sections" :key="section.name" :label="section.name">
                    <option v-for="item in section.items" :key="item.id" :value="item.id">
                        {{ item.label }} · {{ countLabel( item.rows.length, 'paper' ) }}
                    </option>
                </optgroup>
            </select>
        </div>
        <div role="status">
            <p class="subtle">
                {{ countLabel( topic.rows.length, 'paper' ) }} in
                {{ countLabel( topic.groups.length, 'system' ) }}. Each record contains the
                highlighted words. Only Atlas links connect the planets.
            </p>
        </div>
        <button
            v-if="timeline"
            class="action secondary topic-years"
            type="button"
            @click="emit( 'visit', publicationPath( timeline, enabled ) )"
        >
            <MapIcon name="timeline" />
            Timeline · {{ timeline.start }}
            <template v-if="timeline.start !== timeline.end">–{{ timeline.end }}</template>
            <MapIcon name="next" />
        </button>
        <button
            v-if="selection.length === 2"
            class="action secondary topic-compare"
            type="button"
            @click="emit( 'visit', comparePath( ...selection ) )"
        >
            <MapIcon name="compare" />
            Compare {{ selection[ 0 ] }} and {{ selection[ 1 ] }}
            <MapIcon name="next" />
        </button>
        <div class="mode-tabs" role="group" aria-label="Panel contents">
            <button type="button" :aria-pressed="!showLinks" @click="emit( 'links', false )">
                Papers
                <span>{{ topic.rows.length }}</span>
            </button>
            <button type="button" :aria-pressed="showLinks" @click="emit( 'links', true )">
                Links
                <span>{{ links.length }}</span>
            </button>
        </div>
        <template v-if="showLinks">
            <template v-if="topic.links.length">
                <slot />
                <p class="subtle">
                    The map shows {{ links.length }} of {{ countLabel( topic.links.length, 'link' ) }}
                    between these papers. A link can concern another topic.
                </p>
                <RouteList
                    :atlas="atlas"
                    :links="links"
                    @visit="emit( 'visit', $event )"
                    @preview="emit( 'preview', $event )"
                />
            </template>
            <p v-else class="subtle">
                The Atlas records no direct link between these papers. The shared words do not
                establish a link.
            </p>
        </template>
        <template v-else>
            <div
                v-for="group in topic.groups"
                :key="group.system.name"
                :style="{ '--tone': group.system.color }"
            >
                <h3>
                    <MapIcon name="star" />
                    {{ group.system.name }}
                </h3>
                <article v-for="{ planet, quotes } in group.rows" :key="topic.id + '/' + planet.id">
                    <button
                        type="button"
                        :data-topic-paper="planet.id"
                        @click="emit( 'visit', planetPath( planet ) )"
                        @pointerenter="
                            $event.pointerType !== 'touch' && emit( 'preview', 'p-' + planet.id )
                        "
                        @pointerleave="emit( 'preview', '' )"
                        @focus="emit( 'preview', 'p-' + planet.id )"
                        @blur="emit( 'preview', '' )"
                    >
                        <span class="id">{{ planet.id }} · {{ planet.paper.year }}</span>
                        <b>{{ planet.name }}</b>
                        <MapIcon name="next" />
                    </button>
                    <p :data-topic-field="quotes[ 0 ].key">
                        <small>{{ topicFields[ quotes[ 0 ].key ] }}</small>
                        <MarkedPassage :quote="quotes[ 0 ]" />
                    </p>
                    <details v-if="quotes.length > 1">
                        <summary>{{ countLabel( quotes.length - 1, 'other field' ) }}</summary>
                        <p
                            v-for="( quote, i ) in quotes.slice( 1 )"
                            :key="i"
                            :data-topic-field="quote.key"
                        >
                            <small>{{ topicFields[ quote.key ] }}</small>
                            <MarkedPassage :quote="quote" />
                        </p>
                    </details>
                </article>
            </div>
        </template>
    </section>
</template>

<style scoped>
.shared-topic {
    overflow-wrap: anywhere;
}
/* The full heading can wrap on a short landscape screen. Keep the native
   picker in front so touch and keyboard users get the same options. */
.topic-picker {
    position: relative;
    margin-block: 6px 10px;
    border-radius: 6px;
    background: #0d2337;
    border: 1px solid #48667f;
}
.topic-picker:focus-within {
    outline: 3px solid var(--focus);
    outline-offset: 2px;
}
.topic-picker:hover {
    border-color: var(--star-accent);
}
.topic-picker h2 {
    display: flex;
    align-items: center;
    justify-content: space-between;
    margin: 0;
    padding: 11px 12px;
    gap: 10px;
}
.topic-picker .map-icon {
    color: var(--star-accent);
}
select {
    position: absolute;
    inset: 0;
    opacity: 0;
    width: 100%;
    height: 100%;
    font-size: 16px;
    cursor: pointer;
    border: none;
}
h3 {
    display: flex;
    align-items: center;
    gap: 8px;
    font-size: 15px;
    color: var(--tone);
    margin: 18px 0 6px;
}
article {
    padding: 0 12px 7px;
    margin-bottom: 8px;
    border: 1px solid var(--star-edge);
    border-left: 2px solid var(--tone);
    border-radius: 5px;
    background: #0b1f30;
}
article button {
    background: transparent;
    border: none;
    padding: 11px 12px 9px;
    margin: 0 -12px;
    width: calc(100% + 24px);
    color: var(--star-ink);
    display: grid;
    grid-template-columns: minmax(0, 1fr) auto;
    align-items: center;
    gap: 4px 8px;
    font-size: 15px;
    line-height: 1.4;
    text-align: left;
}
article button .map-icon {
    color: var(--star-accent);
    grid-column: 2;
    grid-row: 1/3;
}
.id {
    color: var(--tone);
    font: 600 12px/1.4 var(--star-mono);
}
.shared-topic article p {
    font-size: 14px;
    line-height: 1.5;
    margin: 0 0 6px;
    color: #d8e6f2;
}
small {
    display: block;
    color: var(--star-muted);
    line-height: 1.45;
    font-size: 12px;
    margin-bottom: 2px;
}
summary {
    cursor: pointer;
    font-size: 13px;
    padding: 6px 0;
}
</style>
