<script setup>
import { computed, onMounted, ref } from 'vue';
import { confidenceLabels } from '../contributions.js';
import { rich } from '../reading.js';
import { resultHref } from '../result-search.js';

const { preview } = defineProps( { preview: Object } );
const emit = defineEmits( [ 'add', 'cancel', 'open' ] );
const heading = ref( null );
const { additions, existing, missing = [], duplicates = 0, changes = [] } = preview;
const differences = new Map( changes.map( ( { row, fields } ) => [ resultHref( row ), fields.join( ', ' ) ] ) );
const ids = additions.map( resultHref );
const selected = ref( new Set( ids ) );
const papersOnly = ref( false );
const chosen = computed( () => additions.filter( ( row ) => selected.value.has( resultHref( row ) ) ) );
// Group search results by paper. Keep imported selections in their original file order.
const groups = new Map();
for ( const row of additions ) {
    const key = preview.search ? row.paper.id : 'file';
    if ( !groups.has( key ) ) groups.set( key, [] );
    groups.get( key ).push( row );
}
const choices = computed( () =>
    Array.from( groups, ( [ id, rows ] ) => ( {
        id,
        rows,
        count: rows.filter( ( row ) => selected.value.has( resultHref( row ) ) ).length,
    } ) ),
);
function selectPaper( rows, checked ) {
    for ( const row of rows ) {
        if ( checked ) selected.value.add( resultHref( row ) );
        else selected.value.delete( resultHref( row ) );
    }
}
const sectionName = ( section ) => ( section === 'theory' ? 'Theory' : 'Numerical' );
onMounted( () => heading.value.focus() );
</script>

<template>
    <section class="packet-preview" aria-labelledby="packet-review-title">
        <h3 ref="heading" tabindex="-1" id="packet-review-title">
            {{ preview.search ? 'Select search results' : 'Review import' }}
        </h3>
        <p class="filename">{{ preview.search || preview.name }}</p>
        <div v-if="preview.path" class="saved-path">
            <strong>Result path</strong>
            <p>
                <template v-for="( title, i ) in preview.path.sequence" :key="title">
                    <span v-if="i" aria-hidden="true">→</span>
                    <span class="path-stop">{{ title }}</span>
                </template>
            </p>
            <p v-if="preview.path.changed" class="warning">
                Some source records differ from the file. The path shows the current Atlas records.
            </p>
            <a
                :href="preview.path.href"
                @click.left.exact.prevent="emit( 'open', preview.path.href )"
            >
                Open result path
            </a>
            <small>This opens the path without adding results to your packet.</small>
        </div>
        <p v-else-if="preview.path === null" class="warning">
            The Atlas could not match this sequence to a current shortest path. You can still review
            individual results.
        </p>
        <p v-if="additions.length">
            <template v-if="preview.search">
                {{
                    choices.length > 1
                        ? 'Select papers or individual results.'
                        : 'Choose results to add.'
                }}
                Your saved results stay in the packet.
            </template>
            <template v-else>
                Choose results to add. The Atlas uses its current evidence and keeps your saved
                results.
            </template>
        </p>
        <p v-else>No new results to add. Your packet has not changed.</p>
        <p v-if="changes.length" class="warning">
            {{ changes.length === 1 ? '1 result differs' : changes.length + ' results differ' }}
            from the file. The list identifies the fields that changed.
        </p>
        <details v-if="missing.length" class="unavailable">
            <summary>
                {{ missing.length }} unavailable {{ missing.length === 1 ? 'version' : 'versions' }}
            </summary>
            <p>
                The Atlas could not match the paper, result version, and section. It will skip these
                entries.
            </p>
            <ul>
                <li v-for="( item, i ) in missing" :key="i">
                    {{ item.paperId }} · {{ sectionName( item.section ) }} · {{ item.id }}
                </li>
            </ul>
        </details>
        <details v-if="existing.length" class="already-saved">
            <summary>{{ existing.length }} already saved</summary>
            <ul>
                <li v-for="row in existing" :key="resultHref( row )">
                    {{ row.paper.shortTitle }} · {{ sectionName( row.section ) }} · {{ row.claim.id }}
                    <small v-if="differences.has( resultHref( row ) )" class="difference">
                        Changed · {{ differences.get( resultHref( row ) ) }}
                    </small>
                </li>
            </ul>
        </details>
        <p v-if="duplicates" class="duplicates">
            Skipped {{ duplicates }} duplicate {{ duplicates === 1 ? 'entry' : 'entries' }}.
        </p>
        <template v-if="additions.length">
            <div v-if="additions.length > 1" class="selection-tools">
                <label class="select-all">
                    <input
                        type="checkbox"
                        :checked="chosen.length === ids.length"
                        :indeterminate="chosen.length > 0 && chosen.length < ids.length"
                        @change="selected = new Set( $event.target.checked ? ids : [] )"
                    />
                    Select all {{ additions.length }} results
                </label>
                <button
                    v-if="choices.length > 1"
                    type="button"
                    class="papers-only"
                    :aria-pressed="papersOnly"
                    @click="papersOnly = !papersOnly"
                >
                    Papers only
                </button>
            </div>
            <div class="choices" role="group" aria-label="Available results">
                <div v-for="group in choices" :key="group.id">
                    <label v-if="choices.length > 1" class="select-paper">
                        <input
                            type="checkbox"
                            :checked="group.count === group.rows.length"
                            :indeterminate="group.count > 0 && group.count < group.rows.length"
                            @change="selectPaper( group.rows, $event.target.checked )"
                        />
                        <span>
                            {{ group.rows[ 0 ].paper.shortTitle }} · {{ group.rows[ 0 ].paper.year }}
                        </span>
                        <small>{{ group.count }} / {{ group.rows.length }}</small>
                    </label>
                    <ul v-show="!papersOnly">
                        <li v-for="row in group.rows" :key="resultHref( row )">
                            <label>
                                <input
                                    type="checkbox"
                                    v-model="selected"
                                    :value="resultHref( row )"
                                />
                                <span>
                                    <small>
                                        <b>{{ row.paper.id }} {{ row.code }}</b>
                                        ·
                                        <template v-if="choices.length === 1">
                                            {{ row.paper.shortTitle }} ·
                                        </template>
                                        {{ sectionName( row.section ) }} ·
                                        {{ row.claim.id }}
                                    </small>
                                    <span
                                        class="result-title"
                                        v-html="rich( row.claim.title )"
                                    ></span>
                                    <small>
                                        Atlas confidence · {{ confidenceLabels[ row.status ] }}
                                    </small>
                                    <small
                                        v-if="differences.has( resultHref( row ) )"
                                        class="difference"
                                    >
                                        Changed · {{ differences.get( resultHref( row ) ) }}
                                    </small>
                                </span>
                            </label>
                        </li>
                    </ul>
                </div>
            </div>
        </template>
        <footer>
            <button
                v-if="additions.length"
                type="button"
                class="add-results"
                :disabled="!chosen.length"
                @click="emit( 'add', chosen )"
            >
                Add {{ chosen.length }} {{ chosen.length === 1 ? 'result' : 'results' }}
            </button>
            <button type="button" @click="emit( 'cancel' )">
                {{ additions.length ? 'Cancel' : 'Back to packet' }}
            </button>
        </footer>
    </section>
</template>

<style scoped>
.packet-preview {
    font-size: 14px;
    line-height: 1.45;
    overflow-wrap: anywhere;
}
h3 {
    margin: 0;
    font-size: 17px;
    color: var(--green);
    outline: none;
}
p {
    margin: 6px 0 10px;
}
.filename,
small,
.duplicates {
    display: block;
    color: var(--muted);
    font-size: 13px;
}
.filename {
    margin-top: 0;
}
.saved-path {
    padding: 12px 14px;
    margin-block: 10px;
    border: 1px solid #c5d8ce;
    border-radius: 7px;
    background: #f5faf7;
    color: var(--green);
}
.saved-path a {
    display: inline-block;
    font-weight: 600;
    padding: 5px 0;
}
.path-stop {
    display: inline-block;
    white-space: nowrap;
    font-family: ui-monospace, monospace;
}
.warning {
    padding: 9px 12px;
    border-left: 3px solid #bc883a;
    background: #fff8e9;
}
.difference,
.warning,
.unavailable summary {
    color: #7c490b;
}
summary {
    padding: 6px 0;
    font-weight: 600;
    color: var(--green);
}
ul {
    list-style: none;
    margin: 0;
    padding: 0;
}
details ul,
.choices {
    max-height: 40dvh;
    overflow-y: auto;
}
details li {
    padding: 5px 0;
}
label {
    display: flex;
    align-items: flex-start;
    gap: 10px;
    padding: 12px 4px;
    cursor: pointer;
}
.select-all {
    font-weight: 600;
}
.selection-tools {
    display: flex;
    flex-wrap: wrap;
    justify-content: space-between;
    align-items: center;
    gap: 4px;
    margin-bottom: 4px;
}
.papers-only {
    color: var(--green);
    font-size: 13px;
    padding: 5px 9px;
}
.papers-only[aria-pressed='true'] {
    background: var(--green);
    color: white;
}
input {
    flex: none;
    width: 17px;
    height: 17px;
    margin: 2px 0 0;
    accent-color: var(--green);
}
.choices {
    border-block: 1px solid var(--line);
}
.select-paper {
    align-items: center;
    background: #edf5f1;
    color: var(--green);
    font-weight: 600;
    padding-right: 10px;
}
.select-paper small {
    flex: none;
    margin-left: auto;
}
.select-paper + ul {
    padding-left: 18px;
}
.choices > div + div .select-paper {
    border-top: 1px solid #d6e4dc;
}
.choices li + li {
    border-top: 1px solid var(--line);
}
.choices label:hover {
    background: var(--soft);
}
.choices label > span {
    min-width: 0;
}
.result-title {
    display: block;
    margin: 3px 0;
    font:
        18px/1.3 Georgia,
        serif;
    color: var(--atlas-ink);
}
footer {
    position: sticky;
    bottom: 0;
    display: flex;
    flex-wrap: wrap;
    gap: 10px;
    padding-block: 12px;
    margin-bottom: -12px;
    background: white;
}
button {
    min-height: 40px;
}
.add-results {
    background: var(--green);
    color: white;
}
</style>
