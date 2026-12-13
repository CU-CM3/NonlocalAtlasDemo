<script setup>
const { choosing, count, links } = defineProps( {
    choosing: Boolean,
    count: { type: Number, required: true },
    links: { type: Number, required: true },
} );
defineEmits( [ 'browse', 'clear', 'cancel', 'apply', 'edit', 'restore' ] );
</script>

<template>
    <div class="subgraph-bar" role="group" :aria-label="choosing ? 'Select papers' : 'Subgraph'">
        <div role="status" aria-atomic="true">
            <strong>{{ count }} {{ choosing ? 'selected' : 'papers' }}</strong>
            <small v-if="choosing && count < 2">Select at least 2</small>
            <small v-else>{{ links }} {{ links === 1 ? 'link' : 'links' }}</small>
        </div>
        <template v-if="choosing">
            <button type="button" aria-label="Choose papers from list" @click="$emit( 'browse' )">
                List
            </button>
            <button
                type="button"
                aria-label="Clear selection"
                :disabled="!count"
                @click="$emit( 'clear' )"
            >
                Clear
            </button>
            <button type="button" @click="$emit( 'cancel' )">Cancel</button>
            <button
                type="button"
                class="primary"
                aria-label="View subgraph"
                :disabled="count < 2"
                @click="$emit( 'apply' )"
            >
                View
                <span>subgraph</span>
            </button>
        </template>
        <template v-else>
            <button type="button" aria-label="Edit selection" @click="$emit( 'edit' )">
                Edit
                <span>selection</span>
            </button>
            <button type="button" class="primary" @click="$emit( 'restore' )">Full map</button>
        </template>
    </div>
</template>

<style scoped>
.subgraph-bar {
    flex: none;
    align-self: center;
    display: flex;
    align-items: center;
    gap: 6px;
    margin: 4px 0;
    padding: 4px 5px 4px 14px;
    background: #f5f9f7;
    border: 1px solid #c8dbd2;
    border-radius: 12px;
    color: var(--green);
    font-size: 14px;
    line-height: 1.3;
}
[role='status'] {
    display: grid;
    min-width: 7em;
    font-variant-numeric: tabular-nums;
}
small {
    font-size: 12px;
    color: var(--atlas-muted);
}
button {
    min-height: 40px;
    padding: 6px 10px;
}
button.primary {
    background: var(--green);
    border-color: var(--green);
    color: white;
    font-weight: 600;
}
@media (max-width: 480px) {
    .subgraph-bar {
        padding-inline: 8px 4px;
        gap: 4px;
        font-size: 13px;
    }
    button {
        padding-inline: 6px;
    }
}
@media (max-width: 369px) {
    button.primary span {
        display: none;
    }
}
@media (max-width: 350px) {
    .subgraph-bar {
        gap: 2px;
    }
    button {
        padding-inline: 4px;
    }
}
</style>
