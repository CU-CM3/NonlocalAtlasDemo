<script setup>
defineProps( { origin: String, previous: String, title: String } );
const emit = defineEmits( [ 'return' ] );
const originLabels = {
    reading: 'Paper map',
    galaxy: 'Galaxy',
    map: 'Research map',
    discovery: 'Paper search',
    results: 'Find results',
    workflow: 'Workflow',
};

function goBack() {
    history.back();
}
</script>

<template>
    <header class="article-bar">
        <nav aria-label="Reading history">
            <button type="button" @click="emit( 'return' )">
                <svg viewBox="0 0 24 24" aria-hidden="true">
                    <path d="M20 12H4m7-7-7 7 7 7" />
                </svg>
                {{ originLabels[ origin ] }}
            </button>
            <button
                v-if="previous"
                class="previous-page"
                type="button"
                @click="goBack"
                :title="previous"
            >
                <span>
                    Back
                    <span class="previous-title">· {{ previous }}</span>
                </span>
            </button>
            <slot />
            <span class="atlas-name">
                <img src="/favicon.svg" width="26" height="26" alt="" />
                {{ title }}
            </span>
        </nav>
    </header>
</template>
