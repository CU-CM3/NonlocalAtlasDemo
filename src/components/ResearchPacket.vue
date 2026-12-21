<script setup>
import { computed, nextTick, ref, shallowRef } from 'vue';
import { rich } from '../reading.js';
import { resultHref } from '../result-search.js';
import { researchPacket } from '../research-packet.js';
import { previewPacket } from '../packet-import.js';
import BriefActions from './BriefActions.vue';
import PacketPreview from './PacketPreview.vue';

const { rows, catalog, initialPreview, temporary } = defineProps( {
    rows: Array,
    catalog: Array,
    initialPreview: Object,
    temporary: Boolean,
} );
const emit = defineEmits( [ 'open', 'remove', 'clear', 'add', 'cancel' ] );
const list = ref( null );
const base = location.origin + location.pathname;
const packet = computed( () => researchPacket( rows, base ) );
const input = ref( null );
const choose = ref( null );
const preview = shallowRef( initialPreview );
const reading = ref( false );
const error = ref( '' );
const notice = ref( '' );

async function readPacket( event ) {
    const file = event.target.files[ 0 ];
    if ( !file || reading.value ) return;
    event.target.value = '';
    error.value = '';
    notice.value = '';
    reading.value = true;
    try {
        if ( file.size > 16 * 1024 * 1024 ) {
            error.value = 'This file exceeds 16 MiB. Export a smaller selection and try again.';
            return;
        }
        const value = JSON.parse( await file.text() );
        preview.value = { name: file.name, ...previewPacket( value, catalog, rows, base ) };
    } catch ( reason ) {
        if ( reason instanceof SyntaxError )
            error.value = 'Invalid JSON. Choose a packet or a results export from the Atlas.';
        else if ( reason instanceof DOMException )
            error.value = 'The browser could not read this file. Choose it again.';
        else error.value = reason.message;
    } finally {
        reading.value = false;
    }
}

async function finishReview( additions ) {
    if ( !additions && preview.value.search && preview.value.additions.length ) {
        emit( 'cancel' );
        return;
    }
    if ( additions?.length ) {
        emit( 'add', additions );
        notice.value =
            additions.length === 1 ? 'Added 1 result.' : 'Added ' + additions.length + ' results.';
    }
    preview.value = null;
    await nextTick();
    choose.value?.focus();
}

function open( event ) {
    if ( event.altKey || event.ctrlKey || event.metaKey || event.shiftKey ) return;
    event.preventDefault();
    emit( 'open', event.currentTarget.hash );
}

async function remove( row, index ) {
    notice.value = '';
    emit( 'remove', row );
    await nextTick();
    const buttons = list.value?.querySelectorAll( 'button' );
    if ( buttons?.length ) buttons[ Math.min( index, buttons.length - 1 ) ].focus();
}
</script>

<template>
    <PacketPreview
        v-if="preview"
        :preview="preview"
        @add="finishReview"
        @cancel="finishReview()"
        @open="emit( 'open', $event )"
    />
    <div v-else class="research-packet">
        <div class="packet-import">
            <div>
                <strong v-if="!rows.length">Start with a saved file</strong>
                <small>
                    Choose an Atlas packet, result path, or results export. The file stays in this
                    browser.
                </small>
            </div>
            <input
                ref="input"
                type="file"
                accept=".json,application/json"
                hidden
                @change="readPacket"
            />
            <button
                ref="choose"
                class="choose-file"
                type="button"
                :disabled="reading"
                @click="input.click()"
            >
                {{ reading ? 'Reading file…' : 'Choose JSON file' }}
            </button>
        </div>
        <p v-if="error" class="file-error" role="alert">{{ error }}</p>
        <small v-if="!rows.length">You can also select Save to packet beside any result.</small>
        <template v-else>
            <p aria-live="polite">
                <template v-if="notice">{{ notice }}</template>
                {{ rows.length }} {{ rows.length === 1 ? 'result' : 'results' }} from
                {{ packet.papers.length }} {{ packet.papers.length === 1 ? 'paper' : 'papers' }}
            </p>
            <small>
                {{
                    temporary
                        ? 'Storage is unavailable. Download the packet before you reload.'
                        : 'This tab saves your selection until you clear it or close the tab.'
                }}
            </small>
            <ul ref="list">
                <li v-for="( row, i ) in rows" :key="resultHref( row )">
                    <div>
                        <small>
                            <b>{{ row.paper.id }} {{ row.code }}</b>
                            · {{ row.paper.shortTitle }} ·
                            {{ row.section === 'theory' ? 'Theory' : 'Numerical' }} ·
                            {{ row.claim.id }}
                        </small>
                        <a :href="resultHref( row )" @click="open" v-html="rich( row.claim.title )"></a>
                    </div>
                    <button
                        type="button"
                        :aria-label="
                            'Remove ' + row.claim.id + ' · ' + row.section + ' from packet'
                        "
                        @click="remove( row, i )"
                    >
                        Remove
                    </button>
                </li>
            </ul>
            <div class="packet-actions">
                <BriefActions :brief="packet" packet />
                <button type="button" class="clear" @click="emit( 'clear' )">Clear packet</button>
            </div>
        </template>
    </div>
</template>

<style scoped>
.research-packet {
    font-size: 14px;
    line-height: 1.45;
}
.packet-import {
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    gap: 10px 16px;
    margin-bottom: 14px;
    padding-bottom: 14px;
    border-bottom: 1px solid var(--line);
}
.packet-import div {
    flex: 1 1 15rem;
}
.packet-import strong {
    display: block;
    margin-bottom: 4px;
}
.choose-file {
    min-height: 40px;
    border-color: #abc8ba;
    color: var(--green);
}
.file-error {
    margin-bottom: 12px;
    color: #923b27;
    overflow-wrap: anywhere;
}
p {
    margin: 0 0 4px;
    font-weight: 600;
    color: var(--green);
}
ul {
    max-height: 50dvh;
    overflow: auto;
    margin: 14px -4px 0;
    padding: 0 4px;
    list-style: none;
}
.research-packet:has(textarea) ul {
    max-height: 32dvh;
}
@media (max-width: 540px) {
    ul {
        max-height: 35dvh;
    }
}
li,
.packet-actions {
    display: flex;
    align-items: center;
    justify-content: space-between;
    border-top: 1px solid var(--line);
    gap: 12px;
    padding: 12px 0;
}
li div {
    min-width: 0;
    overflow-wrap: anywhere;
}
small {
    display: block;
    font-size: 13px;
    color: var(--muted);
    margin-bottom: 3px;
}
button {
    font-size: 13px;
    flex: none;
}
.packet-actions {
    align-items: flex-start;
    flex-wrap: wrap;
}
.clear {
    color: var(--green);
    background: transparent;
    border-color: transparent;
}
</style>
