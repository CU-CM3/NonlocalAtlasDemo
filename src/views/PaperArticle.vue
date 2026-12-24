<script setup>
import { inject, provide, ref } from 'vue';
import PaperBody from '../components/PaperBody.vue';
import PaperContents from '../components/PaperContents.vue';
import PaperContext from '../components/PaperContext.vue';
import { paperProof, targetProof } from '../kernel.js';
import { paperHref } from '../router/index.js';
import { paperGroupName } from '../paper-groups.js';

const { page, index } = defineProps( { page: Object, index: Object } );
const group = paperGroupName( page.paper );
const selection = ref( null );
const sections = new Map();
const params = new URLSearchParams( location.hash.split( '?' )[ 1 ] );
const kernel = inject( 'kernel', null );
const reading = inject( 'leanReading' );
const choices = new Map();
function previousChoice( id ) {
    const names = targetProof( kernel, id )?.names;
    if ( !names || names.length < 2 ) return;
    const name = choices.get( id ) || reading.get( 'inline:' + id )?.name;
    return names.includes( name ) && name !== names[ 0 ] ? name : undefined;
}
const invalid = ref(
    page.invalidTarget ||
        ( params.has( 'section' ) && ( params.getAll( 'section' ).length !== 1 || !page.claimSection ) ) ||
        ( params.has( 'proof' ) &&
            ( !page.claimId ||
                !targetProof( kernel, page.claimId )?.names.includes(
                    paperProof( params, page.claimSection ),
                ) ) ),
);
// An ambiguous bookmark cannot silently select the first theorem on the page.
const initialPage = invalid.value ? { ...page, claimId: undefined, claimSection: undefined } : page;
const recovery =
    page.claimId &&
    [ 'theory', 'numerical' ].filter( ( key ) => page[ key ].some( ( row ) => row.claim.id === page.claimId ) );
if ( initialPage.claimId ) {
    const section =
        page.claimSection ||
        ( page.theory.some( ( row ) => row.claim.id === page.claimId ) ? 'theory' : 'numerical' );
    const declaration = paperProof( params, section ) || previousChoice( page.claimId );
    sections.set( section, { id: page.claimId, section, declaration } );
    if ( declaration ) choices.set( page.claimId, declaration );
}

// Preserve the route back to the map and the cached paper's independent scroll position.
function bookmark( item, declaration, closing = false ) {
    if ( closing && selection.value?.section !== item.section ) {
        const prior = sections.get( item.section );
        if ( prior?.id === item.id ) sections.set( item.section, item );
        return;
    }
    if ( item ) {
        if ( declaration ) choices.set( item.id, declaration );
        sections.delete( item.section );
        sections.set( item.section, { ...item, declaration } );
    }
    invalid.value = false;
    selection.value = item;
    const address = paperHref( page.paper.id, item?.id, item?.section );
    const params = new URLSearchParams( location.hash.split( '?' )[ 1 ] );
    params.delete( 'section' );
    params.delete( 'proof' );
    if ( declaration ) params.set( 'proof', declaration );
    const query = params.size ? ( item ? '&' : '?' ) + params.toString() : '';
    if ( location.hash !== address + query ) history.replaceState( history.state, '', address + query );
}

function select( item, section ) {
    if ( item ) return bookmark( item, previousChoice( item.id ) );
    sections.delete( section );
    const other = Array.from( sections.values() ).at( -1 );
    bookmark( other || null, other?.declaration );
}

provide( 'paperBookmark', bookmark );
</script>

<template>
    <PaperContents :page="page" :index="index" />
    <article class="paper-article" :data-tone="index.tones.get( group )">
        <div v-if="invalid" class="lean-address" role="alert" tabindex="-1">
            <strong>Result link unavailable</strong>
            <p v-if="page.invalidTarget">
                The requested result version is unavailable in this paper.
            </p>
            <p v-else>
                This section or proof does not match the requested version. Select a result below.
            </p>
            <a
                v-if="page.alternative"
                :href="paperHref( page.paper.id, page.alternative.id, page.alternative.section )"
            >
                View revised statement {{ page.alternative.id }} and its assumptions
            </a>
            <a
                v-for="key in recovery"
                :key="key"
                :href="paperHref( page.paper.id, page.claimId, key )"
            >
                Open the {{ key === 'theory' ? 'theoretical' : 'numerical' }} result
            </a>
        </div>
        <PaperBody :page="initialPage" :index="index" @select="select" />
        <PaperContext :page="page" :index="index" :selection="selection" />
    </article>
</template>

<style scoped>
.lean-address {
    border: 1px solid #aa7936;
    border-radius: 0.5rem;
    padding: 0.85rem 1rem;
    background: #fff9ed;
    color: #50340d;
}
.lean-address p {
    margin: 0.35em 0;
}
.lean-address a {
    display: inline-block;
    margin-right: 1em;
    padding: 0.3em 0;
}
</style>
