<script setup>
import { computed, ref, watch } from 'vue';
import { searchGalaxy } from './directory.js';
import { rich } from '../reading.js';
import { planetPath, systemPath, topicPath, publicationPath } from './location.js';
import { publicationFilters } from './publicationFilters.js';
import { sharedTopics } from './topics.js';
import { countLabel } from './atlas.js';
import { confidenceLabels } from '../contributions.js';
import MapIcon from './MapIcon.vue';
import SavedTools from './SavedTools.vue';
import PlanetSizes from './PlanetSizes.vue';
import DesignOptions from './DesignOptions.vue';
import { sizeOrder } from './planetSizes.js';

const { atlas, highlighted } = defineProps( { atlas: Object, highlighted: Boolean } );
const emit = defineEmits( [ 'visit' ] );
const query = ref( '' );
const status = ref( '' );
const section = ref( '' );
const matchesOnly = ref( highlighted );
const list = ref( null );
const sizes = ref( false );
const sort = ref( 'total' );
const statuses = computed( () => [ ...new Set( atlas.sites.map( ( s ) => s.status ) ) ] );
const filtered = computed( () =>
    searchGalaxy( atlas, {
        query: query.value,
        status: status.value,
        section: section.value,
        matchesOnly: matchesOnly.value,
    } ),
);
const rows = computed( () => filtered.value.flatMap( ( item ) => item.rows ) );
const bySize = computed( () => sizeOrder( rows.value, sort.value ) );
const topics = computed( () => sharedTopics( atlas ) );
const author = computed( () => {
    if ( section.value || status.value || matchesOnly.value ) return;
    const text = query.value.trim().toLowerCase();
    if ( !text ) return;
    return publicationFilters( atlas ).authors.find( ( name ) => name.label.toLowerCase() === text );
} );
const term = computed( () => {
    if ( section.value || status.value || matchesOnly.value ) return;
    const text = query.value.trim().toLowerCase();
    if ( !text ) return topics.value.first;
    return topics.value.options.find(
        ( item ) => item.label.toLowerCase() === text || item.id === text,
    );
} );
const results = computed( () => rows.value.reduce( ( n, row ) => n + row.results.length, 0 ) );
function first() {
    const row = ( sizes.value ? bySize.value : rows.value )[ 0 ];
    if ( !row && !sizes.value && term.value ) return emit( 'visit', topicPath( term.value ) );
    if ( row ) choose( row );
}
function choose( row ) {
    const result = row.openResult && row.results.length === 1 ? row.results[ 0 ] : undefined;
    openPaper( row.planet, result );
}
function openPaper( planet, result ) {
    // Keep structured filters on the globe. The free text may describe a
    // paper or author and need not appear in any individual result.
    emit( 'visit', planetPath( planet, result ), {
        section: section.value || 'all',
        status: status.value,
        matchesOnly: matchesOnly.value,
    } );
}
watch( [ filtered, sizes, sort ], () => {
    list.value.scrollTop = 0;
} );
</script>

<template>
    <form @submit.prevent="first" class="directory" :class="{ sizing: sizes }">
        <div class="finder-input">
            <MapIcon name="search" />
            <input
                type="search"
                autofocus
                v-model="query"
                placeholder="Title, author, DOI, ID or building (N3 T4)"
                aria-label="Search papers and results"
                autocomplete="off"
            />
        </div>
        <div class="finder-filters">
            <select v-model="section" aria-label="Result section">
                <option value="">Both sections</option>
                <option value="theory">Theory</option>
                <option value="theorem">Theorem records</option>
                <option value="indexed">Indexed theorems</option>
                <option value="numerical">Numerical</option>
                <DesignOptions />
            </select>
            <select v-model="status" aria-label="Result check">
                <option value="">Any check status</option>
                <option v-for="level in statuses" :key="level" :value="level">
                    {{ confidenceLabels[ level ] }}
                </option>
            </select>
        </div>
        <label v-if="highlighted">
            <input type="checkbox" v-model="matchesOnly" />
            Only highlighted results
        </label>
        <div class="search-totals">
            <p role="status">
                {{ countLabel( rows.length, 'paper' ) }}
                <span v-if="results">· {{ countLabel( results, 'result' ) }}</span>
            </p>
            <button type="button" class="show-sizes" data-show-sizes @click="sizes = !sizes">
                <MapIcon :name="sizes ? 'list' : 'orbit'" />
                {{ sizes ? 'Paper list' : 'Planet sizes' }}
            </button>
            <SavedTools @visit="emit( 'visit', $event )" />
        </div>
    </form>
    <div ref="list" class="finder-list">
        <p v-if="!rows.length && ( sizes || !term )">
            No paper matches. Change the search or the filters.
        </p>
        <PlanetSizes
            v-if="sizes && rows.length"
            :rows="bySize"
            :sort="sort"
            @choose="choose"
            @sort="sort = $event"
        />
        <template v-if="!sizes">
            <button
                v-if="author"
                type="button"
                class="shared-topic-entry author-entry"
                @click="emit( 'visit', publicationPath( author ) )"
            >
                <MapIcon name="timeline" />
                <span>
                    Timeline · {{ author.label }}
                    <small>
                        {{ countLabel( author.matches.size, 'paper' ) }} with this author name
                    </small>
                </span>
                <MapIcon name="next" />
            </button>
            <button
                v-if="term"
                type="button"
                class="shared-topic-entry"
                @click="emit( 'visit', topicPath( query.trim() ? term : undefined ) )"
            >
                <MapIcon name="star" />
                <span v-if="query.trim()">
                    Map {{ term.label }} · {{ countLabel( term.rows.length, 'paper' ) }}
                    <small>
                        Search titles, keywords, summaries and reading questions for this term.
                    </small>
                </span>
                <template v-else>
                    Explore {{ countLabel( topics.options.length, 'shared topic' ) }}
                </template>
                <MapIcon name="next" />
            </button>
            <section v-for="area in filtered" :key="area.system.name">
                <button
                    type="button"
                    class="area-title"
                    :style="{ color: area.system.color }"
                    @click="emit( 'visit', systemPath( area.system ) )"
                >
                    <MapIcon name="star" />
                    {{ area.system.name }}
                    <MapIcon name="next" />
                </button>
                <div v-for="{ planet, results } in area.rows" :key="planet.id" class="paper-hit">
                    <button
                        type="button"
                        class="jump"
                        :data-jump="planet.id"
                        @click="openPaper( planet )"
                    >
                        <span>
                            {{ planet.id }}
                            <small>{{ planet.paper.year }}</small>
                        </span>
                        <span>
                            {{ planet.paper.title }}
                            <small>{{ planet.paper.authors.join( ', ' ) }}</small>
                        </span>
                    </button>
                    <button
                        type="button"
                        v-for="result in results"
                        :key="result.code"
                        class="result-hit"
                        :data-jump-result="result.claim.id"
                        @click="openPaper( planet, result )"
                    >
                        <small :style="{ color: result.signal.color }">
                            {{ result.signal.symbol }} {{ result.code }} ·
                            {{ result.building.label }} ·
                            {{ result.statusLabel }}
                        </small>
                        <span v-html="rich( result.claim.title )"></span>
                    </button>
                </div>
            </section>
        </template>
    </div>
</template>

<style scoped>
form {
    flex: none;
    padding: 0 20px 10px;
}
.finder-input,
.finder-filters select {
    display: flex;
    align-items: center;
    gap: 8px;
    padding: 5px 10px;
    border: 1px solid var(--star-edge);
    border-radius: 7px;
    color: var(--star-ink);
    background-color: #0e2134;
}
.finder-input input {
    flex: 1;
    min-width: 0;
    padding: 6px 0;
    font-size: 16px;
    border: 0;
    color: inherit;
    background: none;
    outline: none;
}
.finder-input input::placeholder {
    color: var(--star-muted);
}
.finder-input:focus-within {
    border-color: var(--star-accent);
}
.finder-filters {
    display: grid;
    grid-template-columns: 1fr 1.25fr;
    gap: 8px;
    margin: 10px 0;
}
.finder-filters select {
    min-width: 0;
    min-height: 38px;
    font-size: 14px;
    text-overflow: ellipsis;
}
form label {
    font-size: 14px;
}
.search-totals {
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    justify-content: space-between;
    gap: 6px;
}
form p {
    margin: 0;
    font: 12px var(--star-mono);
    color: var(--star-muted);
}
.search-totals p {
    margin-inline-end: auto;
}
.show-sizes {
    display: flex;
    align-items: center;
    justify-content: center;
    gap: 6px;
    border: 1px solid var(--star-edge);
    border-radius: 5px;
    padding: 5px 9px;
    min-height: 34px;
    color: var(--star-accent);
    font-size: 13px;
    background: transparent;
}
.sizing .show-sizes {
    background: #143950;
    border-color: #477490;
    color: var(--star-ink);
}
@media (min-width: 920px) {
    form.sizing {
        display: grid;
        grid-template-columns: 1fr 1fr;
        gap: 9px 14px;
    }
    .sizing .finder-filters {
        margin: 0;
    }
    .sizing .search-totals {
        grid-column: 1 / -1;
    }
}
@media (min-width: 1160px) {
    form.sizing {
        grid-template-columns: minmax(320px, 1.15fr) minmax(300px, 1fr) auto;
    }
    .sizing .search-totals {
        grid-column: 3;
        grid-row: 1;
    }
}
.finder-list {
    flex: 1;
    min-height: 0;
    overflow-y: auto;
    overscroll-behavior: contain;
    padding: 0 20px 16px;
}
.finder-list button {
    align-items: center;
    text-align: left;
    font-size: 14px;
    background: none;
    padding: 10px 5px;
    border: none;
    width: 100%;
    overflow-wrap: anywhere;
    line-height: 1.42;
}
.area-title,
.shared-topic-entry {
    display: flex;
    gap: 8px;
    font-weight: 600;
    margin-top: 10px;
}
.finder-list .shared-topic-entry {
    margin-top: 0;
    border-block: 1px solid var(--star-edge);
    color: var(--star-accent);
}
.shared-topic-entry .map-icon:last-child,
.area-title .map-icon:last-child {
    margin-left: auto;
}
.paper-hit {
    border-top: 1px solid var(--star-edge);
}
.jump {
    display: grid;
    grid-template-columns: 45px 1fr;
    gap: 10px;
}
.jump span:first-child {
    align-self: start;
    font: 600 13px/1.5 var(--star-mono);
}
.finder-list small {
    display: block;
    margin-top: 3px;
    font-size: 12px;
    color: var(--star-muted);
}
.finder-list .result-hit {
    padding: 6px 5px 10px 18px;
    border-left: 2px solid var(--star-edge);
}
@media (max-width: 445px) {
    form,
    .finder-list {
        padding-inline: 12px;
    }
    .show-sizes,
    .directory :deep(.show-saved) {
        padding: 5px;
        gap: 4px;
    }
    .search-totals {
        gap: 2px;
    }
    .search-totals p {
        display: flex;
        flex-direction: column;
        flex: 1 0 70px;
        white-space: nowrap;
        line-height: 1.4;
    }
    .finder-filters select {
        padding: 4px;
        font-size: 13px;
    }
}
@media (max-width: 359px) {
    .show-sizes .map-icon {
        display: none;
    }
    .finder-filters {
        grid-template-columns: 1fr 1.18fr;
        gap: 5px;
    }
}
</style>
