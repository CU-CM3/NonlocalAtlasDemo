<script setup>
import { computed, nextTick, onBeforeUnmount, onMounted, ref, shallowRef, watch } from 'vue';
import KernelProof from '../components/KernelProof.vue';
import { rich, safeExternalUrl, textTitle } from '../reading.js';
import { paperHref } from '../router/index.js';
import { confidenceLabels, confidenceReason, contributions } from '../contributions.js';
import { libraryCoverage, libraryScope, marks } from '../verification.js';
import {
    addressMatches,
    canonicalDeclaration,
    exactFirst,
    claimQuery,
    followsDependencies,
    downloadPackage,
    kernelHref,
    matchDeclaration,
    loadCatalog,
    proofScopes,
    scopeDescription,
    declarationKind,
    scopeNote,
    targetProof,
} from '../kernel.js';

const { data } = defineProps( { data: Object } );
const kernel = data.kernel;
const papers = new Map( data.papers.map( ( p ) => [ p.id, p ] ) );
const catalog = shallowRef( null );
const search = ref( '' );
const section = ref( 'proofs' );
const scope = ref( '' );
const selection = ref( '' );
const requested = ref( '' );
const list = ref( null );
const detail = ref( null );
const trail = ref( [] );
let resize;
const heading = ref( null );
const query = ref( null );
const proofViewer = ref( null );
const failed = ref( false );
const downloadState = ref( '' );
const missing = ref( '' );
const counts = kernel.counts;
const coverage = libraryCoverage( data.claims, kernel );
const lean = kernel.toolchain.split( ':v' ).at( -1 );
const bytes = new Intl.NumberFormat( 'en', { maximumFractionDigits: 1 } ).format(
    kernel.archiveBytes / 1e6,
);
const tabs = [
    { id: 'proofs', label: 'Linked results', count: counts.targets },
    { id: 'library', label: 'Kernel', count: counts.kernelTheorems },
    { id: 'pending', label: 'No linked code', count: coverage.missing },
];

const claims = computed( () =>
    data.claims.map( ( claim ) => {
        const paper = papers.get( claim.paperId );
        const proof = targetProof( kernel, claim.id );
        const searchable = [
            claim.id,
            paper.title,
            paper.shortTitle,
            ...paper.authors,
            paper.doi,
            claim.number,
            claim.title,
            claim.statement,
            ...claim.assumptions,
            ...( proof?.names || [] ),
        ];
        return {
            id: claim.id,
            paper,
            claim,
            proof,
            section: proof ? 'proofs' : 'pending',
            label: textTitle( claim.title ),
            caption:
                paper.id +
                ( claim.section === 'numerical' ? ' · Numerical · ' : ' · ' ) +
                claim.number,
            search: searchable.join( ' ' ).toLowerCase(),
            href: kernelHref( claim.id ),
        };
    } ),
);
const libraryRows = computed( () =>
    !catalog.value
        ? []
        : Array.from( catalog.value.declarations.values(), ( d ) => {
              const isKernel = d.module.startsWith( 'NonLocalLib.Kernel.' );
              const topic = d.module.split( '.' ).at( -1 );
              const doc = scopeNote( catalog.value, d );
              const kind = isKernel
                  ? d.kind === 'theorem'
                      ? 'theorem'
                      : 'definition'
                  : 'application';
              return {
                  id: d.name,
                  section: 'library',
                  d,
                  kind,
                  topic,
                  label: d.name.slice( d.name.indexOf( '.' ) + 1 ),
                  caption: topic + ' · ' + d.kind,
                  search: ( d.module + ' ' + d.name + ' ' + doc ).toLowerCase(),
                  href: kernelHref( '', d.name ),
              };
          } ),
);
const categories = computed( () =>
    section.value === 'library'
        ? [
              [ 'theorem', 'Kernel theorems' ],
              [ 'definition', 'Definitions & structures' ],
              [ 'application', 'Application declarations' ],
          ]
        : [
              ...Object.entries( proofScopes )
                  .filter( ( [ key ] ) => coverage[ key ] )
                  .map( ( [ key, entry ] ) => [ key, entry.label + ' (' + coverage[ key ] + ')' ] ),
              ...( coverage.numerical
                  ? [ [ 'numerical', 'Numerical links (' + coverage.numerical + ')' ] ]
                  : [] ),
          ],
);

const result = computed( () => {
    const tokens = search.value.toLowerCase().trim().split( /\s+/ ).filter( Boolean );
    const library = section.value === 'library';
    const matchesClaim = claimQuery( search.value, papers );
    const base = library ? libraryRows.value : claims.value;
    const matches = base.filter( ( row ) => {
        if ( row.section !== section.value ) return false;
        if (
            scope.value &&
            scope.value !== ( library ? row.kind : libraryScope( row.claim, row.proof ) )
        )
            return false;
        return library ? tokens.every( ( word ) => row.search.includes( word ) ) : matchesClaim( row );
    } );
    return exactFirst( matches, search.value );
} );
const otherTab = computed( () => {
    const key = search.value.trim().toLowerCase();
    if ( !key || section.value === 'library' ) return;
    return claims.value.find( ( c ) => c.id.toLowerCase() === key && c.section !== section.value );
} );

const current = computed(
    () => result.value.find( ( row ) => row.id === selection.value ) || result.value[ 0 ],
);
function picked( row ) {
    if ( !row?.proof ) return '';
    if ( row.id === selection.value && row.proof.names.includes( requested.value ) )
        return requested.value;
    return matchDeclaration( row.proof, search.value );
}

const activeProof = computed( () => picked( current.value ) );
const currentClaimForDeclaration = computed( () =>
    data.claims.find( ( c ) => c.id === current.value?.d?.claim ),
);
const activeKind = computed( () => declarationKind( current.value?.proof, activeProof.value ) );

function hrefFor( row, path = [] ) {
    if ( path.length && row )
        return kernelHref( row.claim?.id || '', row.d?.name || picked( row ), path );
    return row?.proof?.names.length > 1
        ? kernelHref( row.id, picked( row ) )
        : row?.href || kernelHref();
}

function chooseProof( name ) {
    const row = current.value;
    if ( !row?.proof?.names.includes( name ) ) return;
    selection.value = row.id;
    requested.value = name;
    trail.value = [];
    const url = hrefFor( row );
    if ( location.search !== url.slice( 2 ) ) history.pushState( {}, '', url );
}

const assessments = computed( () => {
    const row = current.value;
    if ( !row?.claim ) return [];
    const sections = contributions( data, row.paper.id );
    return Object.entries( sections ).flatMap( ( [ area, items ] ) =>
        items
            .filter( ( item ) => item.claim.id === row.id )
            .map( ( item ) => ( {
                area,
                label: confidenceLabels[ item.status ],
                reason: confidenceReason( item ),
                correction: item.assessments.some( ( review ) => review.correction ),
                href: './' + paperHref( row.paper.id, row.id, area, activeProof.value ),
            } ) ),
    );
} );

const usages = computed( () => {
    if ( !current.value?.d ) return [];
    const names = catalog.value.children.get( current.value.id ) || [];
    return names.map( ( name ) => {
        const d = catalog.value.declarations.get( name );
        return {
            name,
            id: d.claim || name,
            claim: d.claim,
            href: kernelHref( d.claim || '', name ),
        };
    } );
} );

function focusEntry() {
    const active = list.value?.querySelector( '[aria-current=true]' );
    if ( !active ) return;
    if (
        active.offsetTop < list.value.scrollTop ||
        active.offsetTop + active.offsetHeight > list.value.scrollTop + list.value.clientHeight
    )
        list.value.scrollTop = active.offsetTop - 12;
}

function showDetails() {
    ( heading.value || detail.value )?.focus( { preventScroll: true } );
    detail.value?.scrollIntoView( { block: 'start' } );
}

function jump( id, push = true, name = '', path = [] ) {
    const row = claims.value.find( ( c ) => c.id === id ) || libraryRows.value.find( ( d ) => d.id === id );
    const root = name || row?.d?.name || row?.proof?.names[ 0 ];
    if (
        !row ||
        ( name && !addressMatches( kernel, id, name ) ) ||
        !followsDependencies( catalog.value, root, path )
    ) {
        missing.value = [ id, name, ...path ].filter( Boolean ).join( ' · ' );
        return;
    }
    missing.value = '';
    const tab = row.section;
    if ( tab !== section.value || !result.value.includes( row ) ) {
        section.value = tab;
        search.value = '';
        scope.value = row.kind || '';
    }
    selection.value = row.id;
    requested.value = name;
    trail.value = path;
    const url = hrefFor( row, path );
    if ( push && location.search !== url.slice( 2 ) ) history.pushState( {}, '', url );
    nextTick( () => {
        if ( push ) proofViewer.value?.showRoot();
        focusEntry();
        if ( push ) showDetails();
    } );
}

function switchTab( id, push = true ) {
    trail.value = [];
    if ( push && id !== section.value ) history.pushState( {}, '', kernelHref() );
    requested.value = '';
    missing.value = '';
    section.value = id;
    search.value = '';
    scope.value = id === 'library' ? 'theorem' : '';
    selection.value = '';
    if ( list.value ) list.value.scrollTop = 0;
}

function changeFilter() {
    trail.value = [];
    proofViewer.value?.showRoot();
    requested.value = '';
    missing.value = '';
    selection.value = '';
    if ( list.value ) list.value.scrollTop = 0;
}

function readAddress() {
    const params = new URLSearchParams( location.search );
    const name = canonicalDeclaration( params.get( 'declaration' ) );
    const id = params.get( 'lean' );
    const saved = history.state?.library;
    if ( saved?.release === kernel.digest ) {
        section.value = saved.section;
        scope.value = saved.scope;
        search.value = saved.search;
        selection.value = '';
        requested.value = '';
        missing.value = '';
    } else {
        switchTab( 'proofs', false );
    }
    const path = params.getAll( 'via' ).map( canonicalDeclaration );
    if (
        ( id && !claims.value.some( ( c ) => c.id === id ) ) ||
        ( name && !catalog.value?.declarations.has( name ) ) ||
        ( path.length && !id && !name ) ||
        params.getAll( 'lean' ).length > 1 ||
        params.getAll( 'declaration' ).length > 1
    ) {
        missing.value = [ id, name, ...path ].filter( Boolean ).join( ' · ' ) || 'invalid address';
        return;
    }
    if ( id || name ) jump( id || name, false, id && name ? name : '', path );
}

watch( [ current, activeProof, missing, scope, section, search, trail ], ( [ row ] ) => {
    if ( !catalog.value || missing.value ) return;
    const url = hrefFor( row, trail.value );
    const library = {
        release: kernel.digest,
        section: section.value,
        scope: scope.value,
        search: search.value,
    };
    history.replaceState( { ...history.state, library }, '', url );
    document.title = ( row?.caption || 'Coverage' ) + ' · Lean library · Nonlocal Atlas';
} );
async function load() {
    failed.value = false;
    try {
        catalog.value = await loadCatalog( kernel );
        readAddress();
    } catch {
        failed.value = true;
    }
}
async function download() {
    downloadState.value = 'loading';
    try {
        await downloadPackage( kernel );
        downloadState.value = '';
    } catch {
        downloadState.value = 'failed';
    }
}
onMounted( () => {
    load();
    window.addEventListener( 'popstate', readAddress );
} );
watch( list, ( el ) => {
    resize?.disconnect();
    if ( !el ) return;
    resize = new ResizeObserver( focusEntry );
    resize.observe( el );
    nextTick( focusEntry );
} );
onBeforeUnmount( () => {
    resize?.disconnect();
    window.removeEventListener( 'popstate', readAddress );
} );
</script>

<template>
    <div class="proof-library">
        <a class="skip-link" href="#declaration" @click.prevent="showDetails">Skip to proof</a>
        <header class="library-bar">
            <a class="home" href="./">
                <svg aria-hidden="true" viewBox="0 0 24 24"><path d="M20 12H4m7-7-7 7 7 7" /></svg>
                Nonlocal Atlas
            </a>
            <span>Lean library</span>
            <button
                type="button"
                class="get-project"
                :disabled="downloadState === 'loading'"
                @click="download"
            >
                <svg aria-hidden="true" viewBox="0 0 24 24">
                    <path d="M12 3v12m-5-5 5 5 5-5M4 16v4h16v-4" />
                </svg>
                {{ downloadState === 'loading' ? 'Checking ZIP…' : 'Download project' }}
                <span>{{ bytes }} MB</span>
            </button>
        </header>
        <p v-if="downloadState === 'failed'" class="notice" role="alert">
            Download or checksum failed. Reload this release and try again.
        </p>
        <main class="kernel-workspace">
            <section class="intro" aria-labelledby="library-title">
                <div>
                    <p class="kicker">Lean {{ lean }} · Release {{ kernel.version }}</p>
                    <h1 id="library-title">NonLocalLib</h1>
                    <p>
                        Explore checked steps in the papers or reuse a theorem in your own project.
                    </p>
                </div>
                <dl>
                    <div>
                        <dt>Kernel theorems</dt>
                        <dd>{{ counts.kernelTheorems }}</dd>
                    </div>
                    <div>
                        <dt>Linked declarations</dt>
                        <dd>{{ counts.mappedTheorems }}</dd>
                    </div>
                    <div>
                        <dt>Papers linked</dt>
                        <dd>
                            {{ counts.papers }}
                            <small>/ {{ data.papers.length }}</small>
                        </dd>
                    </div>
                </dl>
            </section>
            <details class="release">
                <summary>Coverage and build instructions</summary>
                <p>
                    The theory results include {{ coverage.full }} fully proved versions,
                    {{ coverage.step }} partial proofs and {{ coverage.model }} related models. A
                    full proof applies to the listed version, including any revised conditions.
                </p>
                <p>
                    The library also links mathematical code for {{ coverage.numerical }}
                    numerical results. Open the experiment in the paper to check which runs were
                    reproduced.
                </p>
                <p>
                    {{ counts.mappedTheorems }} checked Lean declarations correspond to
                    {{ counts.targets }} of {{ data.claims.length }} Atlas result versions.
                    {{ counts.usedKernelTheorems }} of {{ counts.kernelTheorems }} kernel theorems
                    are used by these declarations, directly or through other lemmas. Each step has
                    its own assumptions. Proof coverage alone cannot determine the truth of a full
                    theorem or paper.
                </p>
                <p>
                    The ZIP contains the library, applications, pinned dependencies manifest, audit,
                    tests and a small example project. Extract it, enter the NonLocalLib folder, and
                    run
                    <code>lake build NonLocalLib +NonLocalLib.Application</code>
                    followed by
                    <code>node scripts/audit.mjs</code>
                    . The first build requires Git, Lean via elan and network access to fetch
                    dependencies. Use Node 22.12 or later for the audit.
                </p>
                <p>
                    Mathlib commit
                    <code>{{ kernel.mathlib }}</code>
                </p>
                <p>
                    ZIP SHA-256
                    <code>{{ kernel.archiveSha256 }}</code>
                </p>
                <p>
                    Receipt
                    <code>{{ kernel.digest }}</code>
                </p>
            </details>
            <div v-if="failed" role="alert" class="notice">
                Could not match the Lean code to this release. Check your connection or reload the
                site.
                <button type="button" @click="load">Retry</button>
            </div>
            <p v-else-if="!catalog" class="notice" role="status">Checking Lean sources…</p>
            <div v-else class="columns">
                <section class="index" aria-label="Find Lean declarations">
                    <div class="filter-panel">
                        <div class="views" role="group" aria-label="Browse">
                            <button
                                v-for="tab in tabs"
                                :key="tab.id"
                                type="button"
                                :aria-pressed="section === tab.id"
                                @click="switchTab( tab.id )"
                            >
                                {{ tab.label }}
                                <span>{{ tab.count }}</span>
                            </button>
                        </div>
                        <label class="query">
                            <svg viewBox="0 0 24 24" aria-hidden="true">
                                <circle cx="10" cy="10" r="7" />
                                <path d="m16 16 5 5" />
                            </svg>
                            <input
                                ref="query"
                                v-model="search"
                                type="search"
                                aria-label="Search this list"
                                :placeholder="
                                    section === 'library'
                                        ? 'Module or declaration'
                                        : 'Paper, author, result or ID'
                                "
                                @input="changeFilter"
                            />
                        </label>
                        <div class="filter-meta">
                            <select
                                v-if="section !== 'pending'"
                                v-model="scope"
                                aria-label="Filter by scope"
                                @change="changeFilter"
                            >
                                <option value="">
                                    {{ section === 'library' ? 'All declarations' : 'All scopes' }}
                                </option>
                                <option v-for="[ key, label ] in categories" :key="key" :value="key">
                                    {{ label }}
                                </option>
                            </select>
                            <span role="status">
                                {{ result.length }} {{ result.length === 1 ? 'match' : 'matches' }}
                            </span>
                        </div>
                    </div>
                    <nav ref="list" class="entries" aria-label="Search results">
                        <a
                            v-for="row in result"
                            :key="row.id"
                            :href="hrefFor( row )"
                            :aria-current="!missing && current?.id === row.id ? 'true' : undefined"
                            @click.left.exact.prevent="jump( row.id, true, picked( row ) )"
                        >
                            <span>{{ row.caption }}</span>
                            <strong>{{ row.label }}</strong>
                        </a>
                    </nav>
                </section>

                <section
                    id="declaration"
                    ref="detail"
                    class="detail"
                    tabindex="-1"
                    aria-label="Selected result"
                >
                    <p v-if="missing" class="notice" role="alert">
                        No record for “{{ missing }}” in this release. Choose an entry from the
                        list.
                    </p>
                    <template v-else-if="current">
                        <template v-if="current.claim">
                            <div class="tag-row">
                                <span class="identifier">{{ current.id }}</span>
                                <span
                                    v-if="current.proof && current.claim.section === 'numerical'"
                                    class="pending"
                                >
                                    Numerical result · {{ proofScopes[ activeKind ].label }}
                                </span>
                                <span
                                    v-else-if="current.proof"
                                    class="check-tag"
                                    :data-check="activeKind"
                                >
                                    {{ marks[ activeKind ].label }}
                                </span>
                                <span v-else class="pending">No Lean verification</span>
                            </div>
                            <h2 ref="heading" tabindex="-1" v-html="rich( current.claim.title )"></h2>
                            <a
                                class="paper"
                                :href="
                                    assessments[ 0 ]?.href ||
                                    './' + paperHref( current.paper.id, current.claim.id )
                                "
                            >
                                {{ current.paper.title }} ↗
                            </a>
                            <p class="locator">
                                {{ current.claim.sourceVersion }} · {{ current.claim.locator }}
                            </p>
                            <div :key="current.id" class="review">
                                <p v-for="review in assessments" :key="review.area">
                                    <strong>
                                        Atlas review{{
                                            assessments.length > 1 ? ' · ' + review.area : ''
                                        }}
                                        · {{ review.label }}.
                                    </strong>
                                    {{ review.reason }}
                                    <template v-if="review.correction">
                                        The proposed correction needs a separate statement
                                        comparison.
                                    </template>
                                    <a :href="review.href">See review and conditions ↗</a>
                                </p>
                            </div>
                            <details :key="current.id + '-statement'" class="original">
                                <summary>Atlas statement and assumptions</summary>
                                <p v-html="rich( current.claim.statement )"></p>
                                <ul>
                                    <li
                                        v-for="( hypothesis, i ) in current.claim.assumptions"
                                        :key="i"
                                        v-html="rich( hypothesis )"
                                    ></li>
                                </ul>
                                <p v-html="rich( current.claim.scope )"></p>
                                <a
                                    v-if="safeExternalUrl( current.claim.sourceUrl )"
                                    :href="safeExternalUrl( current.claim.sourceUrl )"
                                    target="_blank"
                                    rel="noopener noreferrer"
                                >
                                    Open cited edition ↗
                                </a>
                            </details>
                            <p v-if="current.proof" class="scope-note" :data-kind="activeKind">
                                <template v-if="current.claim.section === 'numerical'">
                                    This code checks a mathematical property. Reproduction is
                                    reported in the experiment.
                                </template>
                                <template v-else>
                                    {{
                                        scopeDescription( current.claim, current.proof, activeProof )
                                    }}
                                </template>
                            </p>
                            <p v-else class="scope-note">
                                This release has no checked Lean declaration linked to this version.
                                Its mathematical status is a separate question.
                            </p>
                        </template>
                        <template v-else>
                            <div class="tag-row">
                                <span class="identifier">{{ current.d.module }}</span>
                                <span class="scope-tag">{{ current.d.kind }}</span>
                            </div>
                            <h2 ref="heading" tabindex="-1">
                                {{ current.d.name.split( '.' ).at( -1 ) }}
                            </h2>
                            <p
                                v-if="current.d.claim"
                                class="scope-note"
                                :data-kind="current.d.scope"
                            >
                                <strong>{{ proofScopes[ current.d.scope ].label }}.</strong>
                                {{
                                    scopeDescription(
                                        currentClaimForDeclaration,
                                        kernel.byClaim[ current.d.claim ],
                                        current.d.name,
                                    )
                                }}
                                <a
                                    :href="kernelHref( current.d.claim, current.d.name )"
                                    @click.left.exact.prevent="
                                        jump( current.d.claim, true, current.d.name )
                                    "
                                >
                                    Open {{ current.d.claim }} and its scope ↗
                                </a>
                            </p>
                            <p v-else-if="current.kind === 'application'" class="scope-note">
                                Supporting declaration. No Atlas result is attached to this
                                declaration.
                            </p>
                            <p v-else class="import">
                                <code>import {{ current.d.module }}</code>
                            </p>
                        </template>
                        <KernelProof
                            v-if="current.proof || current.d"
                            ref="proofViewer"
                            :key="current.id"
                            :claim="current.claim"
                            :declaration="current.d?.name || activeProof"
                            :trail="trail"
                            @trail="trail = $event"
                            @choose="chooseProof"
                        />
                        <details v-if="usages.length" class="callers">
                            <summary>
                                Used by {{ usages.length }} local
                                {{ usages.length === 1 ? 'declaration' : 'declarations' }}
                            </summary>
                            <ul>
                                <li v-for="usage in usages" :key="usage.name">
                                    <a
                                        :href="usage.href"
                                        @click.left.exact.prevent="
                                            jump( usage.id, true, usage.claim ? usage.name : '' )
                                        "
                                    >
                                        {{ usage.name }}
                                    </a>
                                    <span v-if="usage.claim">· {{ usage.claim }}</span>
                                </li>
                            </ul>
                        </details>
                    </template>
                    <div v-else class="empty">
                        <h2>No matching entries</h2>
                        <a
                            v-if="otherTab"
                            :href="hrefFor( otherTab )"
                            @click.left.exact.prevent="jump( otherTab.id )"
                        >
                            Open {{ otherTab.id }} in
                            {{ otherTab.proof ? 'Linked results' : 'No linked code' }} ↗
                        </a>
                        <p v-else>Try a different search or scope in this list.</p>
                        <button type="button" @click="switchTab( section )">Reset filters</button>
                    </div>
                </section>
            </div>
        </main>
    </div>
</template>

<style scoped>
.proof-library {
    min-height: 100dvh;
    background: #f6f8f7;
    color: #1c3130;
    font:
        15px/1.55 Inter,
        'Segoe UI',
        sans-serif;
    --accent: #145e50;
    --sub: #536765;
    --edge: #d4dfdb;
}
.proof-library svg {
    width: 18px;
    height: 18px;
    fill: none;
    stroke: currentColor;
    stroke-width: 1.8;
    stroke-linecap: round;
    stroke-linejoin: round;
    flex: none;
}
.proof-library a {
    color: var(--accent);
    text-underline-offset: 3px;
}
.library-bar {
    display: flex;
    align-items: center;
    padding: 13px max(4vw, calc((100% - 1440px) / 2));
    gap: 16px;
    border-bottom: 1px solid var(--edge);
    background: white;
    color: var(--sub);
    font-size: 14px;
}
.home,
.get-project {
    display: inline-flex;
    align-items: center;
    gap: 8px;
}
.home {
    font-weight: 700;
    text-decoration: none;
}
.library-bar > span {
    padding-left: 16px;
    border-left: 1px solid var(--edge);
}
.get-project {
    margin-left: auto;
    padding: 9px 15px;
    border: none;
    border-radius: 7px;
    font-weight: 600;
    background: var(--accent);
    color: #fff;
}
.get-project:hover {
    background: #0e4c41;
}
.get-project span {
    font-size: 12px;
    color: #d4efe7;
    font-weight: 400;
}
.kernel-workspace {
    width: min(1440px, 92%);
    max-width: none;
    margin: auto;
    padding: 0 0 40px;
}
.intro {
    display: flex;
    justify-content: space-between;
    align-items: center;
    gap: 25px;
    padding: 28px 0 15px;
}
.kicker,
.identifier,
.entries span {
    font:
        600 12px/1.5 ui-monospace,
        Consolas,
        monospace;
    color: var(--accent);
}
.intro h1 {
    line-height: 1.12;
    font-weight: 640;
    letter-spacing: -0.045em;
    font-size: clamp(30px, 3.3vw, 46px);
    margin: 6px 0;
}
.intro p {
    margin: 0;
    color: var(--sub);
}
.intro .kicker {
    color: var(--accent);
    letter-spacing: 0.06em;
    text-transform: uppercase;
}
.intro dl {
    display: flex;
    margin: 0;
    gap: clamp(16px, 2.7vw, 45px);
}
.intro dl div {
    display: flex;
    flex-direction: column-reverse;
}
.intro dt {
    font-size: 13px;
    color: var(--sub);
}
.intro dd {
    margin: 0;
    font-size: 32px;
    line-height: 1.3;
    letter-spacing: -0.04em;
    font-weight: 600;
    font-variant-numeric: tabular-nums;
}
.intro small {
    color: var(--sub);
    font-size: 19px;
}
.notice {
    padding: 18px 4vw;
    background: #fbf1df;
    color: #714b21;
    overflow-wrap: anywhere;
}
.release {
    font-size: 13px;
    max-width: 86ch;
    color: var(--sub);
    overflow-wrap: anywhere;
}
.release summary {
    cursor: pointer;
    font-weight: 600;
    color: var(--accent);
}
.columns {
    display: grid;
    grid-template-columns: minmax(330px, 0.87fr) minmax(0, 2fr);
    gap: 22px;
    margin-top: 20px;
    align-items: start;
}
.index,
.detail {
    min-width: 0;
    border: 1px solid var(--edge);
    border-radius: 10px;
    background: white;
}
.index {
    position: sticky;
    top: 16px;
    overflow: hidden;
    display: flex;
    flex-direction: column;
    max-height: calc(100dvh - 32px);
}
.filter-panel {
    padding: 14px 15px 10px;
    border-bottom: 1px solid var(--edge);
}
.views {
    display: flex;
    justify-content: space-between;
    gap: 4px;
    margin-bottom: 12px;
}
.views button {
    padding: 6px 5px;
    border: 0;
    font-weight: 600;
    font-size: 13px;
    background: transparent;
    color: var(--sub);
}
.views button[aria-pressed='true'] {
    color: var(--accent);
    background: #e4f2ec;
}
.views button span {
    color: inherit;
    font-size: 12px;
    font-variant-numeric: tabular-nums;
}
.query {
    display: flex;
    gap: 8px;
    align-items: center;
    padding-inline: 10px;
    border: 1px solid #bdcfca;
    border-radius: 7px;
    background: #fafcfb;
    color: var(--sub);
}
.query:focus-within {
    box-shadow: 0 0 0 2px var(--accent);
}
.query input {
    border: 0;
    outline: none;
    padding: 9px 0;
    width: 100%;
    min-width: 0;
    border-radius: 0;
    background: transparent;
    font-size: 14px;
}
.filter-meta {
    display: flex;
    justify-content: space-between;
    gap: 6px;
    align-items: center;
    font-size: 12px;
    color: var(--sub);
    margin-top: 9px;
}
.filter-meta select {
    max-width: 70%;
    padding: 5px 30px 5px 0;
    color: var(--accent);
    border: none;
    background: white;
    font-weight: 600;
}
.entries {
    min-height: 0;
    position: relative;
    overflow-y: auto;
    max-height: 68dvh;
    overscroll-behavior: contain;
    scrollbar-gutter: stable;
}
.entries a {
    display: block;
    padding: 13px 14px 15px;
    border-bottom: 1px solid #e0e8e6;
    text-decoration: none;
    color: #253e3b;
    overflow-wrap: anywhere;
}
.entries a:hover {
    background: #f2f7f5;
}
.entries a:focus-visible {
    outline-offset: -3px;
}
.entries a[aria-current='true'] {
    background: #e7f3ee;
    box-shadow: inset 4px 0 var(--accent);
}
.entries strong {
    display: block;
    margin-top: 4px;
    font-size: 14px;
    line-height: 1.4;
    font-weight: 540;
}
.detail {
    padding: clamp(17px, 2.3vw, 32px);
    overflow-wrap: anywhere;
}
.detail h2 {
    font-size: clamp(21px, 2vw, 28px);
    line-height: 1.25;
    letter-spacing: -0.02em;
    margin: 10px 0 6px;
    scroll-margin-top: 45px;
}
.detail {
    scroll-margin-top: 18px;
}
.detail h2:focus {
    outline: none;
}
.tag-row {
    display: flex;
    gap: 10px;
    flex-wrap: wrap;
    align-items: center;
}
.scope-tag,
.pending {
    padding: 3px 9px;
    font-size: 12px;
    font-weight: 600;
    border-radius: 5px;
    background: #e0f1ea;
    color: #1a5747;
}
.pending {
    color: #475c59;
    background: #edf0ef;
}
.paper {
    font-size: 14px;
}
.locator {
    margin: 6px 0 16px;
    font-size: 13px;
    color: var(--sub);
}
.review {
    font-size: 14px;
    line-height: 1.55;
    color: #495d56;
}
.review p {
    margin: 10px 0;
}
.review strong {
    font-weight: 600;
    color: #30473e;
}
.original {
    padding: 10px 0;
    border-block: 1px solid var(--edge);
    font-size: 14px;
}
.detail summary {
    font-weight: 600;
    cursor: pointer;
    color: #275248;
}
.scope-note {
    margin: 17px 0;
    border-left: 3px solid #82afa1;
    padding-left: 13px;
    color: #425957;
    font-size: 14px;
}
.scope-note[data-kind='counterexample'] {
    border-color: #bd8265;
}
.callers {
    font-size: 14px;
    padding-block: 9px;
    border-top: 1px solid var(--edge);
}
.empty {
    padding: 15px 0;
}
.import {
    background: #ebf5ef;
    padding: 10px;
    color: #21564d;
    border-radius: 5px;
}
@media (max-width: 900px) {
    .kernel-workspace {
        width: 95%;
    }
    .intro {
        flex-wrap: wrap;
        gap: 12px;
    }
    .intro dd {
        font-size: 25px;
    }
    .columns {
        gap: 14px;
        grid-template-columns: 310px minmax(0, 1fr);
    }
}
@media (max-width: 760px) {
    .columns {
        display: flex;
        flex-direction: column;
        align-items: stretch;
        margin-top: 12px;
    }
    .index {
        position: static;
        max-height: none;
    }
    .entries {
        max-height: 23dvh;
    }
    .entries a {
        padding-block: 9px;
    }
    .entries strong {
        font-size: 13px;
    }
    .intro {
        padding: 18px 6px 10px;
    }
    .intro p:not(.kicker),
    .library-bar > span,
    .get-project span {
        display: none;
    }
    .library-bar {
        padding: 10px 3%;
        gap: 6px;
        font-size: 13px;
    }
    .get-project {
        padding: 9px;
    }
    .intro dl {
        width: 100%;
        justify-content: space-between;
        gap: 5px;
    }
    .intro dt {
        font-size: 12px;
    }
    .intro dd {
        font-size: 23px;
    }
    .filter-panel {
        padding: 10px 12px;
    }
    .scope-tag {
        font-size: 11px;
    }
    .detail {
        padding: 15px;
    }
    .detail h2 {
        font-size: 21px;
    }
}
</style>
