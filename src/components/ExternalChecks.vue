<script setup>
import { onDeactivated, ref, useId } from 'vue';
import { safeExternalUrl } from '../reading.js';
import { downloadJson } from '../download.js';
import { externalEvidenceBrief } from '../research-tools.js';

const { paper, checks, sources, catalog } = defineProps( {
    paper: Object,
    checks: Array,
    sources: Array,
    catalog: Boolean,
} );
const dialog = ref( null );
const heading = useId();
onDeactivated( () => dialog.value?.close() );

function downloadEvidence() {
    const brief = externalEvidenceBrief( {
        paper,
        checks,
        sources,
        catalog,
        base: location.origin + location.pathname,
    } );
    const doi = paper.doi.replace( /[^a-z0-9.-]+/gi, '-' );
    downloadJson( `atlas-${doi}-external-evidence.json`, brief );
}
</script>

<template>
    <button
        type="button"
        class="external-checks"
        :class="{ matched: checks.length }"
        aria-haspopup="dialog"
        @click="dialog.showModal()"
    >
        <svg v-if="checks.length" viewBox="0 0 24 24" aria-hidden="true">
            <path d="M12 3 4 6v5c0 5 4 8 8 10 4-2 8-5 8-10V6Z" />
            <path d="M8 12h8M12 8v8" />
        </svg>
        External checks
        <b>{{ checks.length }}</b>
        <svg viewBox="0 0 16 16" aria-hidden="true"><path d="m6 4 4 4-4 4" /></svg>
    </button>
    <Teleport to="body">
        <dialog ref="dialog" class="checks-dialog" :aria-labelledby="heading">
            <header class="help-heading">
                <h2 :id="heading">External checks</h2>
                <form method="dialog"><button autofocus>Close</button></form>
            </header>
            <div class="help-body">
                <h3>{{ paper.title }}</h3>
                <p v-if="!checks.length">The Atlas has no external record for this paper.</p>
                <p>
                    Only Atlas checks set the confidence for each result. External projects can use
                    a different edition or check only part of the paper.
                </p>
                <section v-for="check in checks" :key="check.project">
                    <a :href="safeExternalUrl( check.url )" target="_blank" rel="noopener">
                        {{ check.project }} ↗
                    </a>
                    <p>{{ check.scope }}</p>
                    <small>
                        <a
                            v-if="check.versionUrl"
                            :href="safeExternalUrl( check.versionUrl )"
                            target="_blank"
                            rel="noopener"
                        >
                            {{ check.version }} ↗
                        </a>
                        <template v-else>{{ check.version }}</template>
                        · Source date {{ check.checkedAt }}
                    </small>
                    <p v-if="check.curatorNote">
                        <strong>Atlas summary of the notes.</strong>
                        {{ check.curatorNote }}
                    </p>
                    <p v-if="check.notesUrl">
                        <a :href="safeExternalUrl( check.notesUrl )" target="_blank" rel="noopener">
                            Open formalization notes ↗
                        </a>
                    </p>
                </section>
                <button
                    v-if="checks.length"
                    type="button"
                    class="export-evidence"
                    @click="downloadEvidence"
                >
                    Download evidence brief (JSON)
                </button>
                <details v-if="sources.length" :open="!checks.length">
                    <summary>Sources and import dates</summary>
                    <div v-for="source in sources" :key="source.project">
                        <a :href="safeExternalUrl( source.url )" target="_blank" rel="noopener">
                            {{ source.project }} ↗
                        </a>
                        <small>
                            {{ source.manual ? 'Manual entry' : 'Catalog import' }} ·
                            <time :datetime="source.updatedAt">{{ source.updatedAt }}</time>
                        </small>
                    </div>
                </details>
            </div>
        </dialog>
    </Teleport>
</template>

<style scoped>
button.external-checks {
    display: flex;
    align-items: center;
    width: fit-content;
    max-width: 100%;
    min-height: 36px;
    gap: 6px;
    padding: 5px 0;
    margin-top: 12px;
    border: none;
    font-size: 13px;
    color: var(--muted);
}
.paper-contents .external-checks {
    margin-top: 20px;
    padding-block: 9px;
    width: 100%;
    border-top: 1px solid var(--line);
    border-radius: 0;
}
.external-checks.matched {
    color: var(--green);
    font-weight: 600;
}
.external-checks b {
    margin-left: auto;
    padding: 1px 6px;
    border-radius: 5px;
    background: var(--soft);
    font-variant-numeric: tabular-nums;
}
.external-checks.matched b {
    background: #e4f1eb;
}
.external-checks svg {
    width: 17px;
    fill: none;
    stroke: currentColor;
    stroke-width: 1.7;
    stroke-linecap: round;
    stroke-linejoin: round;
}
.checks-dialog {
    width: min(34rem, calc(100% - 24px));
    max-height: calc(100dvh - 32px);
    padding: 0;
    color: var(--atlas-ink);
    border: 1px solid var(--line);
    border-radius: 14px;
    box-shadow: 0 16px 60px #102c2333;
    font-size: 14px;
    line-height: 1.55;
    overflow-wrap: anywhere;
}
.checks-dialog::backdrop {
    background: #25292d52;
}
.checks-dialog[open] {
    display: flex;
    flex-direction: column;
}
h3 {
    font:
        20px/1.35 Georgia,
        serif;
    margin: 0;
}
section,
details {
    border-top: 1px solid var(--line);
    margin-top: 16px;
    padding-top: 14px;
}
section a {
    font-weight: 600;
}
section p {
    margin: 7px 0;
}
.export-evidence {
    margin-top: 14px;
    color: var(--green);
}
small,
time {
    font-size: 13px;
    color: var(--muted);
}
details div {
    display: flex;
    flex-wrap: wrap;
    justify-content: space-between;
    gap: 4px 16px;
    margin-top: 10px;
}
@media (max-width: 930px) {
    .paper-contents .external-checks {
        margin: -14px 0;
        padding: 4px 0;
        border: none;
        width: fit-content;
    }
}
</style>
