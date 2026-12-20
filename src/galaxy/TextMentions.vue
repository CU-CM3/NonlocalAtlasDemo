<script setup>
import { computed, ref } from 'vue';
import { rich } from '../reading.js';
import { countLabel } from './atlas.js';
import { distancePath, mentionPath, planetPath, resultPathHref } from './location.js';
import { mentionFields } from './mentions.js';
import MarkedPassage from './MarkedPassage.vue';
import MapIcon from './MapIcon.vue';
import BuildingIcon from './BuildingIcon.vue';
import PairTools from './PairTools.vue';

const { planets, planet, pair, landed } = defineProps( {
    planets: Array,
    planet: Object,
    pair: Object,
    landed: Boolean,
} );
const emit = defineEmits( [ 'visit', 'preview', 'open' ] );
const picker = ref( null );
const position = computed( () => planet.mentions.indexOf( pair ) );
const related = computed( () =>
    planet.mentions.filter(
        ( other ) =>
            other !== pair &&
            [ other.from, other.to ].some( ( site ) => site === pair.from || site === pair.to ),
    ),
);
function jump( reference ) {
    emit( 'visit', mentionPath( planet, reference, landed ) );
}
function step( offset ) {
    const n = planet.mentions.length;
    jump( planet.mentions[ ( position.value + n + offset ) % n ] );
}
function follow( other ) {
    picker.value.focus();
    picker.value.scrollIntoView( { block: 'center' } );
    jump( other );
}
</script>
<template>
    <div class="mentions">
        <select
            aria-label="Paper with text mentions"
            :value="planet.id"
            @change="emit( 'visit', mentionPath( planets[ $event.target.selectedIndex ], null, landed ) )"
        >
            <option v-for="p in planets" :key="p.id" :value="p.id">
                {{ p.id }} · {{ p.name }} · {{ p.mentions.length }}
            </option>
        </select>
        <div v-if="planet.mentions.length > 1" class="pair-picker">
            <button
                type="button"
                class="icon-button"
                aria-label="Previous mention"
                @click="step( -1 )"
            >
                <MapIcon name="previous" />
            </button>
            <select
                ref="picker"
                aria-label="Text mention"
                :value="pair.id"
                @change="jump( planet.mentions[ $event.target.selectedIndex ] )"
            >
                <option v-for="( item, i ) in planet.mentions" :key="item.id" :value="item.id">
                    {{ item.from.code }} → {{ item.to.code }} · {{ i + 1 }}/{{
                        planet.mentions.length
                    }}
                </option>
            </select>
            <button type="button" class="icon-button" aria-label="Next mention" @click="step( 1 )">
                <MapIcon name="next" />
            </button>
        </div>

        <h2 role="status">{{ pair.from.code }} mentions {{ pair.to.code }}</h2>
        <p class="subtle">
            Select the gold arrow to read the passage. A mention alone cannot prove a result or
            change its check status.
        </p>

        <div class="ends">
            <button
                v-for="site in [ pair.from, pair.to ]"
                :key="site.claim.id"
                type="button"
                :data-open-mention="site.code"
                :style="{ '--signal': site.signal.color }"
                @click="emit( 'visit', planetPath( planet, site, landed ) )"
                @pointerenter="$event.pointerType !== 'touch' && emit( 'preview', site.code )"
                @pointerleave="emit( 'preview', '' )"
                @focus="emit( 'preview', site.code )"
                @blur="emit( 'preview', '' )"
            >
                <BuildingIcon
                    :section="site.section"
                    :theorem="site.building.shape === 'tower'"
                    :design="site.building.design"
                />
                <span>
                    <b>
                        {{ site.code }} · {{ site.building.label || 'Result' }} · v{{
                            site.claim.version
                        }}
                    </b>
                    <span v-html="rich( site.claim.title )"></span>
                    <small>{{ site.signal.symbol }} {{ site.statusLabel }}</small>
                </span>
                <MapIcon name="next" />
            </button>
        </div>

        <section
            v-for="( quote, i ) in pair.quotes"
            :key="pair.id + i"
            :data-mention-field="quote.key"
            tabindex="-1"
        >
            <h4>{{ pair.from.code }} · {{ mentionFields[ quote.key ] }}</h4>
            <blockquote>
                <MarkedPassage :quote="quote" />
            </blockquote>
        </section>
        <p class="subtle">
            {{ pair.number }} identifies {{ pair.to.code }} in the same paper. A passage can also
            explain a limitation.
        </p>
        <PairTools
            :from="pair.from"
            :to="pair.to"
            @locate="emit( 'visit', distancePath( planet, pair.from, pair.to, landed ) )"
            @open="( href, trigger ) => emit( 'open', href, trigger )"
        />
        <template v-if="related.length">
            <h4>More mentions with {{ pair.from.code }} or {{ pair.to.code }}</h4>
            <div class="related">
                <button
                    v-for="other in related"
                    :key="other.id"
                    type="button"
                    :data-mention="other.id"
                    @click="follow( other )"
                >
                    {{ other.from.code }} → {{ other.to.code }}
                </button>
            </div>
        </template>
        <button
            type="button"
            class="action secondary"
            data-result-path
            @click="emit( 'visit', resultPathHref( pair.from ) )"
        >
            <MapIcon name="path" />
            Find a path from {{ planet.id }}/{{ pair.from.code }}
            <MapIcon name="next" />
        </button>
        <button
            type="button"
            class="action secondary full-surface"
            @click="emit( 'visit', planetPath( planet, null, landed ) )"
        >
            {{ planet.id }} · {{ landed ? 'Inspect all' : 'Show all' }}
            {{ countLabel( planet.sites.length, 'building' ) }}
            <MapIcon name="next" />
        </button>
    </div>
</template>

<style scoped>
[data-mention-field] {
    scroll-margin-block-start: 10px;
}
[data-mention-field]:focus {
    border-radius: 4px;
    outline: 2px solid #ffdb80;
    outline-offset: 4px;
}
.mentions {
    font-size: 14px;
    line-height: 1.5;
    overflow-wrap: anywhere;
}
.mentions select,
.related button {
    border: 1px solid var(--star-edge);
    border-radius: 6px;
    color: var(--star-ink);
    background: #0d2337;
    font:
        560 13px/1.4 system-ui,
        sans-serif;
    padding: 7px 10px;
    min-height: 38px;
    max-width: 100%;
}
.mentions select {
    width: 100%;
    text-overflow: ellipsis;
}
.mentions h2 {
    margin-top: 13px;
}
.pair-picker {
    display: flex;
    gap: 6px;
    margin: 8px 0;
}
.pair-picker select {
    text-align: center;
    min-width: 0;
}
.mentions .subtle {
    margin: 6px 0 12px;
}
.ends {
    display: grid;
    gap: 6px;
}
.ends button {
    display: flex;
    gap: 9px;
    align-items: center;
    padding: 10px;
    border: 1px solid var(--star-edge);
    background: #0e2336;
    font-size: 13px;
    color: var(--signal);
    text-align: left;
    line-height: 1.35;
    width: 100%;
}
.ends button > svg:first-child {
    flex: none;
    width: 42px;
}
.ends button > span {
    flex: 1;
    min-width: 0;
}
.ends button > span > span {
    color: var(--star-ink);
    display: block;
    font-weight: 550;
    margin: 3px 0 5px;
}
.ends small {
    font-size: 12px;
    font-weight: 560;
}
.map-icon {
    color: var(--star-accent);
    width: 16px;
}
.mentions section,
.mentions > h4 {
    margin-top: 16px;
}
blockquote {
    color: #dcebf6;
    border-left: 2px solid #f9d79a;
    padding-left: 12px;
    margin: 0 0 14px;
}
.related {
    display: flex;
    flex-wrap: wrap;
    gap: 6px;
}
.related button {
    color: var(--star-accent);
    font-family: var(--star-mono);
}
.full-surface,
[data-result-path] {
    width: 100%;
    margin-top: 14px;
}
@media (max-width: 355px) {
    .ends button > svg:first-child {
        width: 30px;
    }
}
</style>
