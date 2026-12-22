<script setup>
import { theoremMatrixHref } from '../search-location.js';

const emit = defineEmits( [ 'open' ] );
</script>

<template>
    <a
        class="theorem-matrix"
        :href="theoremMatrixHref"
        aria-label="Theorem matrix"
        title="Theorem matrix"
        @click.left.exact.prevent="emit( 'open', theoremMatrixHref, $event.currentTarget )"
    >
        <svg viewBox="0 0 24 24" width="19" height="19" aria-hidden="true">
            <rect x="3" y="3" width="18" height="18" rx="2" />
            <path d="M3 9h18M3 15h18M9 3v18M15 3v18" />
        </svg>
        <span>
            <span>Theorem</span>
            matrix
        </span>
    </a>
</template>
