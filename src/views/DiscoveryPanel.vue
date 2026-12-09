<script setup>
import { onBeforeUnmount, onMounted } from 'vue';
import { createDiscoveryView } from '../discovery-view.js';
import { publicDiscovery } from '../discovery.js';

const { data } = defineProps( { data: Object } );
const emit = defineEmits( [ 'open-paper' ] );
const state = { data, run: null, busy: false, controller: null };
const { renderRun, runAgent } = createDiscoveryView( {
    document,
    state,
    openPaper: ( id ) => emit( 'open-paper', id ),
} );
const loading = new AbortController();
function cancelRun() {
    state.controller?.abort();
}

onMounted( async () => {
    window.addEventListener( 'pagehide', cancelRun );
    renderRun();
    if ( !data.scope.discovery?.savedSearch ) return;
    try {
        const response = await fetch( './data/discovery.json', { signal: loading.signal } );
        if ( !response.ok ) throw new Error( 'Cannot load the saved search.' );
        const saved = await response.json();
        if ( saved && !state.run ) state.run = publicDiscovery( saved );
    } catch {
        if ( loading.signal.aborted ) return;
        state.snapshotUnavailable = true;
    }
    if ( !state.runLive && !loading.signal.aborted ) renderRun();
} );
onBeforeUnmount( () => {
    window.removeEventListener( 'pagehide', cancelRun );
    loading.abort();
    cancelRun();
} );

function submitSearch( event ) {
    const topic = event.target.elements.namedItem( 'agent-topic' );
    if ( topic.value.trim().length < 3 ) {
        topic.setCustomValidity( 'Enter at least 3 characters for the search topic.' );
        topic.reportValidity();
        return;
    }
    runAgent( 'discover' );
}

function downloadRun() {
    if ( !state.run ) return;
    const link = document.createElement( 'a' );
    link.href = URL.createObjectURL(
        new Blob( [ JSON.stringify( state.run, null, 2 ) ], { type: 'application/json' } ),
    );
    link.download = 'atlas-research-run.json';
    link.click();
    setTimeout( () => URL.revokeObjectURL( link.href ), 1000 );
}
</script>

<template>
    <section aria-labelledby="search-title" id="discovery-panel" class="discovery-panel">
        <header class="workflow-intro"><h1 id="search-title">Paper search</h1></header>
        <section class="citation-audit" aria-labelledby="audit-heading">
            <div>
                <h2 id="audit-heading">Atlas citations</h2>
                <p>Check references in the atlas independently of the keyword search.</p>
            </div>
            <div class="audit-actions">
                <button
                    type="button"
                    id="run-audit"
                    @click="runAgent( 'audit' )"
                    title="Compare citations with reference lists in Crossref. This checks bibliographic records only."
                >
                    Check citations
                </button>
                <button type="button" id="cancel-audit" @click="cancelRun" disabled hidden>
                    Cancel check
                </button>
            </div>
        </section>
        <form id="discovery-search" @submit.prevent="submitSearch" aria-label="Search papers">
            <div class="discovery-search-heading">
                <label for="agent-topic">Search keywords</label>
                <fieldset class="discovery-range">
                    <legend>Publication date</legend>
                    <div class="range-switch">
                        <span class="range-thumb" aria-hidden="true"></span>
                        <label>
                            <input
                                id="date-scope"
                                type="radio"
                                name="discovery-date"
                                value="scope"
                                checked
                            />
                            <span>Through {{ data.scope.researchYearMax }}</span>
                        </label>
                        <label>
                            <input
                                id="date-today"
                                type="radio"
                                name="discovery-date"
                                value="today"
                            />
                            <span>Through today</span>
                        </label>
                    </div>
                </fieldset>
            </div>
            <div class="discovery-search-row">
                <input
                    id="agent-topic"
                    type="search"
                    :value="data.scope.discovery?.query || data.scope.topic"
                    @input="$event.target.setCustomValidity( '' )"
                    minlength="3"
                    maxlength="200"
                    required
                />
                <button
                    id="run-discovery"
                    type="submit"
                    class="primary"
                    title="Find papers by keyword and date, remove duplicates, and identify candidates citing a core paper"
                >
                    Search papers
                </button>
                <button id="cancel-run" @click="cancelRun" type="button" disabled hidden>
                    Cancel search
                </button>
            </div>
        </form>
        <p id="agent-status" role="status"></p>
        <section class="discovery-results" aria-labelledby="run-summary">
            <div id="run-metrics" class="discovery-metrics"></div>
            <header class="run-header">
                <h2 id="run-summary">Search results</h2>
                <button
                    type="button"
                    id="download-run"
                    @click="downloadRun"
                    disabled
                    title="Save results, screening decisions, and sources as JSON"
                >
                    Export search results
                </button>
            </header>
            <p id="run-query" class="run-query" hidden></p>
            <div id="run-results"></div>
        </section>
        <details id="run-log-details" class="discovery-run-details" hidden>
            <summary>Run details</summary>
            <ol id="agent-log" class="agent-log"></ol>
        </details>
    </section>
</template>
