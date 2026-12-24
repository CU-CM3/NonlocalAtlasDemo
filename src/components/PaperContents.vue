<script setup>
import { ref } from 'vue';
import { confidenceExplanations, confidenceLabels } from '../contributions.js';
import ExternalChecks from './ExternalChecks.vue';
import VerificationKey from './VerificationKey.vue';

const { page, index, prefix } = defineProps( {
    page: Object,
    index: Object,
    prefix: { type: String, default: '' },
} );
const emit = defineEmits( [ 'jump' ] );
const { paper } = page;
const explain = ref( false );
const external = index.checksFor( paper );
const counts = {
    theory: page.theory.length,
    numerical: page.numerical.length,
    citations: page.incoming.length + page.outgoing.length,
};
const sections = {
    overview: 'Overview',
    theory: 'Theory',
    numerical: 'Numerical results',
    citations: 'Citations',
};

function jump( id ) {
    if ( prefix ) return emit( 'jump', id );
    const section = document.getElementById( id );
    section.querySelector( 'h1, h2' ).focus( { preventScroll: true } );
    section.scrollIntoView();
}
</script>

<template>
    <aside class="paper-contents">
        <nav aria-label="On this page">
            <strong>{{ prefix ? 'In this paper' : 'On this page' }}</strong>
            <p v-if="prefix" class="current-paper-title">
                {{ paper.mapLabel || paper.shortTitle }}
            </p>
            <button v-for="( title, id, i ) in sections" :key="id" type="button" @click="jump( id )">
                <span>0{{ i + 1 }}</span>
                {{ title }}
                <small v-if="prefix && id !== 'overview'" class="section-count">
                    {{ counts[ id ] }}
                </small>
            </button>
        </nav>
        <div class="confidence-key">
            <strong>Atlas confidence</strong>
            <button
                class="explain-levels"
                type="button"
                :aria-expanded="explain"
                aria-controls="confidence-levels"
                @click="explain = !explain"
            >
                {{ explain ? 'Hide definitions' : 'Explain levels' }}
            </button>
            <ul id="confidence-levels">
                <li v-for="( label, status ) in confidenceLabels" :key="status">
                    <i :data-status="status"></i>
                    {{ label }}
                    <small v-if="status === 'lean'">Theory</small>
                    <small v-if="status === 'reproducible'">Numerical</small>
                    <p v-if="explain">{{ confidenceExplanations[ status ] }}</p>
                </li>
            </ul>
            <template v-if="explain">
                <VerificationKey />
                <p class="verification-help">
                    The square shows the review. A strip below its number shows a Lean check for
                    theory or a recorded run for a numerical result. A dashed strip marks a related
                    mathematical model.
                </p>
            </template>
        </div>
        <ExternalChecks :paper="paper" :checks="external" :sources="index.sources" />
    </aside>
</template>
