<script setup>
import { computed } from 'vue';
import { buildingTypes } from './resultLabels.js';
import BuildingIcon from './BuildingIcon.vue';

const { sites, site, examples, paperIds } = defineProps( {
    sites: Array,
    site: Object,
    examples: Boolean,
    paperIds: Boolean,
} );
const emit = defineEmits( [ 'choose', 'show' ] );
const types = computed( () => buildingTypes( sites ) );

function code( row ) {
    return paperIds ? row.claim.paperId + '/' + row.code : row.code;
}
</script>

<template>
    <div class="building-types">
        <div v-for="{ section, groups } in types" :key="section" :data-building-section="section">
            <strong>
                {{ section === 'theory' ? 'T · Theory' : 'N · Experiments and methods' }}
            </strong>
            <div
                v-for="group in groups"
                :key="group.design"
                :data-building-type="group.design"
                class="type-entry"
            >
                <BuildingIcon
                    :section="section"
                    :theorem="group.sites[ 0 ].building.shape === 'tower'"
                    :design="group.design"
                />
                <button
                    v-if="examples || !paperIds"
                    class="show-type"
                    type="button"
                    :data-show-type="group.key"
                    :data-guide="examples ? 'type/' + group.key : undefined"
                    :aria-label="
                        ( examples ? 'Map results' : 'Highlight buildings' ) +
                        ' · ' +
                        group.name +
                        ' · ' +
                        group.sites.length
                    "
                    @click="emit( 'show', group.key )"
                >
                    {{ group.name }} · {{ group.sites.length }}
                    <small>{{ group.detail }}</small>
                </button>
                <div v-else>
                    {{ group.name }} · {{ group.sites.length }}
                    <small>{{ group.detail }}</small>
                </div>
                <div
                    class="examples"
                    :class="{
                        single: group.sites.length === 1 || examples,
                        short: !paperIds && group.sites.length <= 3,
                    }"
                >
                    <button
                        v-for="row in examples ? group.sites.slice( 0, 1 ) : group.sites"
                        :key="code( row )"
                        :data-type-result="code( row )"
                        :aria-current="site === row ? 'true' : undefined"
                        :aria-label="code( row ) + ' · ' + row.textTitle + ' · ' + row.statusLabel"
                        :title="row.textTitle + ' · ' + row.statusLabel"
                        type="button"
                        :style="{ '--signal': row.signal.color }"
                        @click="emit( 'choose', row )"
                    >
                        {{ row.signal.symbol }} {{ code( row ) }}
                    </button>
                </div>
            </div>
        </div>
    </div>
</template>

<style scoped>
.building-types {
    container: designs / inline-size;
    font-size: 14px;
    line-height: 1.38;
    color: var(--star-ink);
    overflow-wrap: anywhere;
}
.building-types strong {
    display: block;
    color: var(--star-accent);
    margin-top: 10px;
    padding-bottom: 6px;
}
.type-entry {
    display: grid;
    grid-template-columns: 48px minmax(0, 1fr) auto;
    align-items: center;
    gap: 6px 9px;
    padding: 7px 0;
    border-top: 1px solid var(--star-edge);
}
.type-entry svg {
    width: 48px;
    height: 40px;
    color: #bad8ea;
}
.type-entry small {
    display: block;
    font-size: 13px;
    color: var(--star-muted);
}
.show-type {
    text-align: left;
    padding: 3px 0;
    background: transparent;
    border: 0;
    color: var(--star-accent);
    font: inherit;
    font-weight: 600;
    text-decoration: underline;
    text-decoration-color: color-mix(in srgb, currentColor 55%, transparent);
    text-underline-offset: 3px;
    border-radius: 3px;
}
.show-type small {
    font-weight: 400;
    display: inline-block;
    width: 100%;
}
.show-type:hover {
    background: #142c43;
    color: var(--star-ink);
    text-decoration-color: currentColor;
}
.examples {
    grid-column: 2 / -1;
    display: flex;
    flex-wrap: wrap;
    gap: 5px;
}
.examples.single {
    grid-column: 3;
}
@container designs (width >= 411px) {
    .examples.short {
        grid-column: 3;
    }
}
.examples button {
    white-space: nowrap;
    color: var(--signal);
    font: 600 13px var(--star-mono);
    background: #0d2137;
    border: 1px solid var(--star-edge);
    border-radius: 5px;
    min-height: 36px;
    padding: 4px 8px;
}
.examples button:hover,
.examples button[aria-current] {
    border-color: var(--signal);
    background: color-mix(in srgb, var(--signal) 11%, #081524);
}
@container designs (width < 302px) {
    .type-entry {
        grid-template-columns: 43px 1fr;
    }
    .examples.single {
        grid-column: 2;
    }
}
</style>
