<script setup>
// The close button stays in the parent dialog. Make the short guide
// keyboard-scrollable if it has to replace the full guide.
defineProps( { unavailable: Boolean } );
const mapHash = window.location.hash || '#galaxy';
</script>

<template>
    <div class="guide-notice" :tabindex="unavailable ? 0 : undefined">
        <template v-if="unavailable">
            <p role="alert">The full guide could not load. You can still use these controls.</p>
            <p>
                To try again,
                <a :href="mapHash" target="_blank" rel="noopener">open this map in a new tab</a>
                and select the guide.
            </p>
        </template>
        <p v-else role="status">Loading the full guide…</p>
        <h3>Find a paper</h3>
        <p>
            Select a star to see a research area. Each planet represents one paper. A larger planet
            has more results. Press
            <b>/</b>
            to search by title or paper ID.
        </p>
        <h3>See the whole planet</h3>
        <p>
            Drag to rotate. Select
            <b>Far side</b>
            to see the other half. Each building represents one result. A gold arrow points to a
            result that another record mentions.
        </p>
        <p>
            In Orbit or Land, select the same building again or choose
            <b>Exit focus</b>
            to restore the previous view.
        </p>
        <h3>Compare two buildings</h3>
        <p>
            Use
            <b>Measure</b>
            to select two buildings. A shared term can bring them closer. The distance cannot tell
            you if the results agree.
        </p>
        <h3>Group the results</h3>
        <p>
            Select
            <b>Land</b>
            to group the buildings by type. Rectangular platforms hold theory results (T). Round
            platforms hold experiments and numerical methods (N). Select
            <b>Orbit</b>
            to see the original positions.
        </p>
        <h3>Check the evidence</h3>
        <p>
            Open
            <b>Theorem matrix</b>
            in the top bar to see all theory reviews. Select
            <b>Checks</b>
            to read the colors and symbols. Each check applies to one version of one result. Select
            its building to read the statement and evidence.
        </p>
    </div>
</template>

<style scoped>
.guide-notice {
    padding: 0 20px 18px;
    overflow-y: auto;
    overscroll-behavior: contain;
    color: #cadae6;
    font-size: 14px;
    line-height: 1.55;
}
.guide-notice:focus-visible {
    outline-offset: -3px;
}
p {
    margin: 0;
}
h3 {
    margin: 15px 0 4px;
    color: var(--star-ink);
    font-size: 15px;
}
b {
    color: var(--star-accent);
}
a {
    color: var(--star-accent);
    text-underline-offset: 3px;
}
</style>
