<script setup>
import { nextTick, ref, watch } from 'vue';
const { href, subject = 'search' } = defineProps( { href: String, subject: String } );
const label = subject[ 0 ].toUpperCase() + subject.slice( 1 ) + ' link';
const message = ref( '' );
const manual = ref( null );
const field = ref( null );
watch(
    () => href,
    () => {
        message.value = '';
        manual.value = null;
    },
);

async function copy() {
    const original = href;
    const url = new URL( original, location.href ).href;
    try {
        await navigator.clipboard.writeText( url );
        if ( original !== href ) return;
        manual.value = null;
        message.value = label + ' copied.';
    } catch {
        if ( original !== href ) return;
        manual.value = url;
        message.value = 'Copy the selected ' + subject + ' link.';
        await nextTick();
        field.value?.focus();
        field.value?.select();
    }
}
</script>

<template>
    <div class="search-link">
        <button type="button" @click="copy">Copy {{ subject }} link</button>
        <small role="status">{{ message }}</small>
        <input v-if="manual" ref="field" :aria-label="label" readonly :value="manual" />
    </div>
</template>

<style scoped>
.search-link {
    display: flex;
    align-items: center;
    flex-wrap: wrap;
    gap: 6px 12px;
}
.search-link small {
    color: var(--muted);
    font-size: 13px;
}
.search-link small:empty {
    display: none;
}
.search-link input {
    width: min(100%, 23rem);
    padding: 6px;
    font: inherit;
}
</style>
