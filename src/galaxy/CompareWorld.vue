<script setup>
import { computed, nextTick, ref, watch } from 'vue';
import { confidenceLabels } from '../contributions.js';
import { rich } from '../reading.js';
import { paperHref } from '../router/index.js';
import { countLabel, sections, signals } from './atlas.js';
import { planetPath } from './location.js';
import GalaxyScene from './GalaxyScene.vue';
import MapIcon from './MapIcon.vue';
import ResultStatus from './ResultStatus.vue';
import SavedTools from './SavedTools.vue';

const { atlas, end, routes, partner } = defineProps( {
    atlas: Object,
    end: Object,
    routes: Object,
    partner: Object,
} );
const emit = defineEmits( [ 'choose', 'visit', 'open' ] );
const scene = ref( null );
const info = ref( null );
const picker = ref( null );
const reading = ref( false );
const quality = ref( 'loading' );
let pendingScroll = 0;
const planet = computed( () => end.planet );
const site = computed( () => end.current );
const surface = computed( () => ( {
    level: 'surface',
    planet: planet.value,
    comparing: true,
    choice: site.value,
} ) );
const groups = computed( () =>
    Object.entries( sections ).map( ( [ key, name ] ) => ( {
        name,
        sites: end.sites.filter( ( row ) => row.section === key ),
    } ) ),
);
const theorems = computed( () => end.sites.filter( ( row ) => row.building.shape === 'tower' ).length );
const counts = computed( () => {
    const tally = new Map();
    for ( const row of end.sites ) tally.set( row.status, ( tally.get( row.status ) || 0 ) + 1 );
    return tally;
} );
const documentLink = computed( () =>
    paperHref( planet.value.id, site.value?.claim.id, site.value?.section ),
);
function pick( code ) {
    emit(
        'choose',
        end.sites.find( ( item ) => item.code === code ),
    );
}
watch(
    site,
    () => {
        pendingScroll = 0;
        if ( info.value ) info.value.scrollTop = 0;
    },
    { flush: 'post' },
);
function remember() {
    return {
        id: planet.value.id,
        camera: scene.value?.readCamera(),
        scroll: info.value?.scrollTop,
        reading: reading.value,
    };
}
function restore( views ) {
    const saved = views.find( ( item ) => item.id === planet.value.id );
    if ( !saved ) return;
    scene.value?.restoreCamera( saved.camera );
    reading.value = !!saved.reading;
    nextTick( () => {
        if ( info.value ) info.value.scrollTop = saved.scroll;
        if ( quality.value === 'loading' && saved.scroll > info.value?.scrollTop )
            pendingScroll = saved.scroll;
    } );
}
// The note below the results appears only after we check the GPU. It can
// change the maximum scroll offset on a small screen.
watch(
    quality,
    ( mode ) => {
        if ( mode === 'fallback' && pendingScroll && info.value )
            info.value.scrollTop = pendingScroll;
        pendingScroll = 0;
    },
    { flush: 'post' },
);
defineExpose( { reset: () => scene.value?.reset(), remember, restore } );
</script>

<template>
    <section
        class="compare-world"
        :class="{ reading }"
        :data-world="planet.id"
        :aria-label="planet.id + ' · ' + planet.name"
        :style="{ '--planet': planet.color, '--signal': site?.signal.color || planet.color }"
    >
        <header>
            <button
                type="button"
                class="world-name"
                :aria-label="'Open ' + planet.id + ' surface'"
                :title="planet.paper.title"
                @click="emit( 'visit', planetPath( planet, site ) )"
            >
                <span>
                    {{ planet.id }}
                    <span class="world-year">· {{ planet.paper.year }}</span>
                    <small>· {{ planet.system }}</small>
                </span>
                <strong>{{ planet.name }}</strong>
            </button>
            <div class="world-camera">
                <button
                    class="icon-button"
                    type="button"
                    :aria-label="'Zoom out on ' + planet.id"
                    @click="scene.zoom( 0.8 )"
                >
                    <MapIcon name="minus" />
                </button>
                <button
                    class="icon-button"
                    type="button"
                    :aria-label="'Zoom in on ' + planet.id"
                    @click="scene.zoom( 1.25 )"
                >
                    <MapIcon name="plus" />
                </button>
                <button
                    class="icon-button"
                    type="button"
                    :aria-label="'Reset ' + planet.id + ' camera'"
                    title="Reset view"
                    @click="
                        reading = false;
                        scene.reset();
                    "
                >
                    <MapIcon name="focus" />
                </button>
            </div>
        </header>

        <GalaxyScene
            ref="scene"
            :view="surface"
            :atlas="atlas"
            :routes="routes"
            :skip-label="'Skip to ' + planet.id + ' results'"
            @skip="( picker.disabled ? info : picker ).focus( { preventScroll: true } )"
            @quality="quality = $event"
            @choose="emit( 'choose', $event === site ? undefined : $event )"
        />
        <div class="world-choices">
            <div class="world-picker">
                <select
                    ref="picker"
                    :aria-label="'Select a result from ' + planet.id"
                    :value="site?.code || ''"
                    :title="site ? site.code + ' · ' + site.textTitle : 'All results'"
                    :disabled="!end.sites.length"
                    @change="pick( $event.target.value )"
                >
                    <option value="">
                        {{ end.sites.length ? 'All' : 'No results listed' }}
                    </option>
                    <template v-for="group in groups" :key="group.name">
                        <optgroup v-if="group.sites.length" :label="group.name">
                            <option v-for="row in group.sites" :key="row.code" :value="row.code">
                                {{ row.code }} · {{ row.building.label || group.name
                                }}{{ row === site ? '' : ' · ' + row.textTitle }}
                            </option>
                        </optgroup>
                    </template>
                </select>
                <button
                    v-if="end.sites.length > 2"
                    class="icon-button turn-world"
                    type="button"
                    :aria-label="'Turn ' + planet.id + ' to the far side'"
                    title="Show far side (End)"
                    @click="scene.flip()"
                >
                    <MapIcon name="turn" />
                </button>
                <button
                    class="icon-button read-world"
                    type="button"
                    :aria-expanded="reading"
                    :aria-label="( reading ? 'Show globe for ' : 'Show details for ' ) + planet.id"
                    :title="reading ? 'Show globe' : 'Show details'"
                    @click="reading = !reading"
                >
                    <MapIcon :name="reading ? 'collapse' : 'expand'" />
                </button>
            </div>
            <div
                ref="info"
                class="world-info"
                tabindex="0"
                :aria-label="'Results on ' + planet.id"
                role="region"
            >
                <div v-if="site" :data-picked="site.claim.id">
                    <ResultStatus :site="site">
                        <span class="version">Version {{ site.claim.version }}</span>
                        <h3 v-html="rich( site.claim.title )"></h3>
                    </ResultStatus>
                </div>
                <div v-else>
                    <div class="district-counts">
                        <span>
                            Theory
                            <strong>{{ groups[ 0 ].sites.length }}</strong>
                        </span>
                        <span>{{ countLabel( theorems, 'theorem' ) }}</span>
                        <span>
                            Numerical
                            <strong>{{ groups[ 1 ].sites.length }}</strong>
                        </span>
                    </div>
                    <div class="world-statuses">
                        <span
                            v-for="[ status, n ] in counts"
                            :key="status"
                            :style="{ color: signals[ status ].color }"
                        >
                            {{ signals[ status ].symbol }} {{ n }} {{ confidenceLabels[ status ] }}
                        </span>
                    </div>
                    <p class="subtle">{{ planet.paper.title }}</p>
                </div>
                <a
                    :href="documentLink"
                    @click.left.exact.prevent="emit( 'open', documentLink, $event.currentTarget )"
                >
                    {{ site ? 'Result and evidence' : 'Open paper' }}
                    <MapIcon name="open" />
                </a>
                <SavedTools
                    v-if="site"
                    :site="site"
                    :partner="partner"
                    @visit="emit( 'visit', $event )"
                />
                <p v-if="quality === 'fallback'" class="subtle">
                    Simplified view · WebGL unavailable
                </p>
            </div>
        </div>
    </section>
</template>

<style scoped>
.compare-world {
    display: grid;
    grid-template-rows: auto minmax(0, 1fr) min(244px, 37%, max(94px, 100% - 222px));
    min-width: 0;
    min-height: 0;
    --gutter: clamp(12px, 2.9vw, 68px);
    border-top: 1px solid var(--star-edge);
    background: radial-gradient(
        ellipse at 50% 38%,
        color-mix(in srgb, var(--planet) 7%, transparent),
        transparent 71%
    );
}
.compare-world + .compare-world {
    border-left: 1px solid var(--star-edge);
}
.compare-world header,
.world-camera {
    display: flex;
    align-items: center;
}
.compare-world header {
    padding: 11px var(--gutter) 0;
    justify-content: space-between;
    gap: 6px;
    min-width: 0;
}
.world-name {
    display: grid;
    min-width: 0;
    text-align: left;
    color: var(--star-ink);
    border: none;
    background: none;
    gap: 3px;
    padding: 3px;
}
.world-name span {
    color: var(--planet);
    font: 600 12px var(--star-mono);
}
.world-name small {
    font: inherit;
    font-weight: normal;
}
.world-name strong {
    font-size: clamp(16px, 1.6vw, 26px);
    line-height: 1.22;
    letter-spacing: -0.03em;
}
.world-name:hover strong {
    color: var(--planet);
}
.world-name span,
.world-name strong {
    overflow: hidden;
    white-space: nowrap;
    text-overflow: ellipsis;
}
.compare-world > .galaxy-stage {
    grid-area: auto;
}
.world-choices {
    display: grid;
    grid-template-rows: auto minmax(0, 1fr);
    min-height: 0;
    min-width: 0;
    padding: 12px var(--gutter) 0;
    background: #041120ce;
    border-top: 2px solid color-mix(in srgb, var(--signal) 65%, transparent);
}
.world-picker {
    display: flex;
    gap: 4px;
    align-items: center;
    min-width: 0;
}
.world-picker .turn-world {
    flex: none;
    color: var(--star-accent);
}
.world-picker .read-world {
    display: none;
}
.world-choices select {
    width: 100%;
    min-width: 0;
    min-height: 38px;
    border: 1px solid var(--star-edge);
    background-color: #10263d;
    color: var(--star-ink);
    padding: 6px 8px;
    border-radius: 6px;
    text-overflow: ellipsis;
    font-size: 14px;
}
.world-info {
    min-width: 0;
    min-height: 0;
    overflow-y: auto;
    overscroll-behavior: contain;
    scrollbar-width: thin;
    padding: 10px 4px 12px;
    font-size: 14px;
    line-height: 1.45;
    overflow-wrap: anywhere;
}
.world-info h3 {
    margin: 7px 0 4px;
    font-size: 16px;
    line-height: 1.3;
}
.world-info :deep(p) {
    margin: 6px 0;
}
.world-info a {
    display: inline-flex;
    gap: 6px;
    align-items: center;
    color: var(--star-accent);
    font-size: 14px;
    text-decoration: none;
    min-height: 34px;
}
.world-info a:hover {
    text-decoration: underline;
}
.version {
    font-size: 12px;
    color: var(--star-muted);
    margin-left: 12px;
    white-space: nowrap;
}
.district-counts,
.world-statuses {
    display: flex;
    flex-wrap: wrap;
    gap: 5px 16px;
    margin-bottom: 12px;
}
.district-counts {
    font-size: 15px;
}
.district-counts strong {
    color: var(--planet);
}
.world-statuses {
    font-size: 13px;
}
@media (max-width: 1080px) {
    .world-name small {
        display: none;
    }
}
@media (max-width: 830px) {
    .world-camera button:not(:last-child) {
        display: none;
    }
}
@media (max-width: 650px) {
    .compare-world {
        --gutter: 9px;
        grid-template-rows: auto minmax(0, 1fr) min(49%, max(96px, 100% - 220px));
    }
    .compare-world header {
        padding-top: 6px;
        gap: 0;
        align-items: start;
    }
    .world-name {
        flex: 1;
        min-height: 61px;
        align-content: start;
    }
    .world-name span {
        font-size: 11px;
        line-height: 1.8;
    }
    .world-name strong {
        font-size: 14px;
        white-space: normal;
        overflow-wrap: anywhere;
    }
    .world-choices {
        padding-top: 8px;
    }
    .world-choices select,
    .world-info h3,
    .world-info a,
    .district-counts {
        font-size: 13px;
    }
    .world-info {
        font-size: 13px;
        padding: 8px 1px 4px;
    }
    .version {
        display: block;
        margin-left: 0;
    }
    .world-statuses,
    .district-counts {
        display: grid;
        gap: 4px;
    }
}
@media (max-height: 490px) {
    .compare-world {
        --gutter: 9px;
    }
    .compare-world header {
        grid-column: 1 / -1;
        padding: 0 8px;
        align-items: center;
        min-height: 36px;
    }
    .world-name {
        min-height: 0;
        display: flex;
        gap: 8px;
        align-items: center;
    }
    .world-name strong {
        font-size: 13px;
        white-space: nowrap;
    }
    .world-name span {
        flex: none;
        font-size: 11px;
    }
    .world-name small {
        display: none;
    }
    .world-choices {
        padding-top: 5px;
        background: #05132161;
        border: none;
    }
    .world-choices select {
        font-size: 13px;
        min-height: 32px;
        padding: 3px 5px;
    }
}
@media (max-height: 490px) and (min-width: 560px) {
    .compare-world {
        grid-template-columns: max(46%, min(153px, 63%)) minmax(0, 1fr);
        grid-template-rows: auto minmax(0, 1fr);
    }
}
/* When neither column has room for text next to its globe, the reader
   can expand the result for just that paper. Keep the selector in reach. */
@media (max-height: 420px) and (max-width: 559px) {
    .compare-world {
        --gutter: 5px;
        grid-template-rows: auto minmax(0, 1fr) 42px;
    }
    .world-picker .read-world {
        display: inline-grid;
        flex: none;
        color: var(--star-accent);
    }
    .world-picker .icon-button {
        min-height: 32px;
        height: 32px;
        width: 32px;
    }
    .compare-world:not(.reading) .world-info,
    .compare-world.reading .turn-world {
        display: none;
    }
    .compare-world.reading > .galaxy-stage {
        visibility: hidden;
        grid-area: 2 / 1;
    }
    .compare-world.reading .world-choices {
        grid-area: 2 / 1 / -1;
        background: #071626ef;
    }
    .compare-world header {
        padding-inline: var(--gutter);
        min-height: 32px;
    }
    .world-camera .icon-button {
        min-height: 32px;
        width: 32px;
        height: 32px;
    }
}
@media (max-height: 490px) and (max-width: 479px) {
    .world-name .world-year {
        display: none;
    }
}
/* Put the ID and selector on the same line to keep the globe usable
   when the whole window is only a few hundred pixels tall. */
@media (max-height: 356px) and (max-width: 559px) {
    .compare-world {
        grid-template-columns: auto minmax(0, 1fr);
        grid-template-rows: 40px minmax(0, 1fr);
    }
    .compare-world header {
        grid-column: 1;
        padding: 0;
    }
    .world-name {
        min-width: 28px;
        justify-content: center;
    }
    .world-name strong {
        display: none;
    }
    .compare-world > .galaxy-stage,
    .compare-world.reading > .galaxy-stage,
    .world-info {
        grid-area: 2 / 1 / -1 / -1;
    }
    .world-choices {
        display: contents;
    }
    .world-info {
        background: #071626ef;
        padding-inline: 8px;
    }
    .world-picker {
        grid-area: 1 / 2;
        gap: 1px;
        padding-inline-end: 3px;
    }
    .world-picker .icon-button,
    .world-camera .icon-button {
        width: 28px;
    }
}
@media (max-height: 356px) and (max-width: 405px) {
    .world-choices select {
        padding-inline-start: 3px;
        padding-right: 14px !important;
        background-position:
            calc(100% - 8px) 50%,
            calc(100% - 4px) 50% !important;
        font-size: 12px;
    }
}
</style>
