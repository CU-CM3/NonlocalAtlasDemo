<template>
    <button
        class="start-selection"
        type="button"
        aria-label="Select papers"
        title="Select papers to view a subgraph"
    >
        <svg
            viewBox="0 0 20 20"
            width="18"
            height="18"
            fill="none"
            stroke="currentColor"
            stroke-width="1.6"
            aria-hidden="true"
        >
            <path d="M5 14 10 5l5 9H5Z" />
            <circle cx="10" cy="5" r="3" />
            <circle cx="5" cy="14" r="3" />
            <circle cx="15" cy="14" r="3" />
        </svg>
        <span>
            Select
            <span class="select-suffix">papers</span>
        </span>
    </button>
</template>

<style scoped>
button.start-selection {
    display: inline-flex;
    align-items: center;
    gap: 6px;
    color: var(--green);
    background: var(--soft);
    font-weight: 600;
}
.start-selection circle {
    fill: white;
}
.start-selection:hover {
    background: var(--selected);
}
@media (max-width: 450px) {
    .select-suffix {
        display: none;
    }
}
</style>
