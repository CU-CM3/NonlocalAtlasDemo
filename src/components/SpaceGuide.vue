<script setup>
defineProps( { years: { type: Object, required: true } } );
</script>

<template>
    <p v-if="years.first < years.last">
        Height above each research area shows the publication year ({{ years.first }}–{{
            years.last
        }}). Newer papers sit higher.
    </p>
    <p v-else-if="years.first === years.last">All papers are from {{ years.first }}.</p>
    <h3>3D controls</h3>
    <p>
        Drag to rotate. Hold Shift while dragging to pan. Scroll to zoom around the pointer. On a
        touchscreen, move two fingers together to pan. Pinch to zoom.
    </p>
    <p>Hold a movement key to keep moving. Zoom in to see more titles and publication years.</p>
    <dl class="shortcuts">
        <dt>
            <kbd>W</kbd>
            /
            <kbd>S</kbd>
        </dt>
        <dd>Move closer or farther away.</dd>
        <dt>
            <kbd>A</kbd>
            /
            <kbd>D</kbd>
        </dt>
        <dd>Move left or right.</dd>
        <dt>
            <kbd>E</kbd>
            /
            <kbd>Q</kbd>
        </dt>
        <dd>Move up or down.</dd>
        <dt>Arrow keys</dt>
        <dd>Pan the map.</dd>
        <dt>
            <kbd>Shift</kbd>
            + arrows
        </dt>
        <dd>Rotate the map.</dd>
        <dt>
            <kbd>+</kbd>
            /
            <kbd>−</kbd>
        </dt>
        <dd>Zoom in or out.</dd>
        <dt><kbd>F</kbd></dt>
        <dd>Center and zoom in on the paper you select or hover over.</dd>
        <dt><kbd>Home</kbd></dt>
        <dd>Reset the view.</dd>
    </dl>
    <h3>Inspect papers and connections</h3>
    <p>
        Hover over a paper or use Tab to preview its authors and a finding. Press Escape to dismiss
        the preview. Select or tap a paper to keep its details on the map and see its connections.
        Citation arrows point to cited papers. Framework arrows point to source papers.
    </p>
    <ul>
        <li>
            Use the focus button beside Close to center the paper and zoom in. Select Show in 2D to
            center its card on the map.
        </li>
        <li>
            Choose Select papers, then select markers or use the list. Select View subgraph to see
            only those papers and the connections between them. Use Edit selection to change the
            group. Full map restores your previous view.
        </li>
        <li>
            Keep one paper open and hover over another marker or use Tab. On a touchscreen, hold the
            second marker. The preview shows how the papers connect under the current filters.
        </li>
        <li>
            If markers overlap, use Nearby in the paper panel to inspect another paper at that spot.
            The list changes as you rotate or zoom.
        </li>
        <li>
            Open Connection evidence. Select Trace to keep a line highlighted as you move the map.
            Select Clear trace to see all connections again. Hover over a row or use Tab to preview
            a different connection.
        </li>
        <li>
            Select Fit connection to see both papers. Select Restore view to return to your previous
            angle, zoom, and position.
        </li>
        <li>
            Select a title to read the evidence. Select Show on map to visit the connected paper.
            Use Back to retrace your steps.
        </li>
    </ul>
</template>

<style scoped>
.shortcuts {
    display: grid;
    grid-template-columns: max-content 1fr;
    gap: 6px 16px;
    margin: 12px 0;
}
.shortcuts dd {
    margin: 0;
}
.shortcuts kbd {
    display: inline-block;
    min-width: 1.75em;
    padding: 0 4px;
    text-align: center;
    color: var(--green);
    background: #f5f9f7;
    border: 1px solid #d9e3de;
    border-radius: 4px;
    font-family: inherit;
    font-size: 12px;
    font-weight: 600;
}
</style>
