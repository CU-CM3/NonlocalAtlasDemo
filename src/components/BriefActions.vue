<script setup>
import { computed, nextTick, ref, watch } from 'vue';
import { downloadBibliography, downloadJson } from '../download.js';
import { agentPrompt } from '../research-tools.js';
import { packetPrompt } from '../research-packet.js';

const { brief, comparison, packet } = defineProps( {
    brief: Object,
    comparison: Boolean,
    packet: Boolean,
} );
const expanded = ref( !comparison && !packet );
const preview = ref( null );
const message = ref( '' );
const prompt = computed( () => ( packet ? packetPrompt( brief ) : agentPrompt( brief ) ) );
watch( prompt, () => ( message.value = '' ) );

async function copy( linkOnly = false ) {
    const original = prompt.value;
    const text = linkOnly ? brief.briefUrl : original;
    try {
        await navigator.clipboard.writeText( text );
        if ( original === prompt.value )
            message.value = linkOnly ? 'Brief link copied.' : 'Prompt copied.';
    } catch {
        if ( original !== prompt.value ) return;
        expanded.value = true;
        await nextTick();
        if ( !preview.value || original !== prompt.value ) return;
        preview.value.focus();
        const start = original.indexOf( text );
        preview.value.setSelectionRange( start, start + text.length );
        message.value = 'Clipboard access failed. Copy the selected text manually.';
    }
}

function downloadBrief() {
    const filename = packet
        ? 'atlas-research-packet.json'
        : comparison
          ? 'atlas-comparison.json'
          : `atlas-${brief.result?.claim.id || brief.paper.id}-brief.json`;
    downloadJson( filename, brief );
}
</script>

<template>
    <div class="brief-actions" :class="{ 'pair-tools': comparison || packet }">
        <label v-if="expanded">
            Agent prompt
            <textarea ref="preview" :value="prompt" readonly rows="6" spellcheck="false"></textarea>
        </label>
        <div class="actions">
            <button
                v-if="comparison || packet"
                type="button"
                :aria-expanded="expanded"
                @click="expanded = !expanded"
            >
                {{ expanded ? 'Hide prompt' : 'Preview prompt' }}
            </button>
            <button type="button" class="copy-prompt" @click="copy()">Copy prompt</button>
            <button v-if="!packet" type="button" @click="copy( true )">Copy brief link</button>
            <button type="button" @click="downloadBrief">Download JSON</button>
            <button
                v-if="packet || comparison"
                type="button"
                @click="
                    downloadBibliography( packet ? brief.papers : [ brief.paper, brief.comparison ] )
                "
            >
                Download BibTeX
            </button>
        </div>
        <p role="status">{{ message }}</p>
    </div>
</template>

<style scoped>
.brief-actions {
    display: grid;
    gap: 10px;
    font-size: 14px;
    min-width: 0;
}
textarea {
    display: block;
    width: 100%;
    margin-top: 4px;
    font: inherit;
    font-size: 13px;
    padding: 8px;
    color: var(--atlas-ink);
    background: var(--soft);
    border: 1px solid #becac5;
    border-radius: 5px;
    resize: vertical;
}
p {
    margin: 0;
    font-size: 13px;
    color: var(--muted);
}
p:empty {
    display: none;
}
.actions {
    display: flex;
    flex-wrap: wrap;
    gap: 8px;
    font-size: 13px;
    color: var(--green);
}
button.copy-prompt {
    background: var(--green);
    color: white;
}
@media (max-width: 540px) {
    .pair-tools {
        width: 100%;
    }
    .pair-tools .actions {
        display: grid;
        grid-template-columns: repeat(2, minmax(0, 1fr));
    }
    .pair-tools button {
        min-height: 42px;
        padding-inline: 6px;
    }
}
</style>
