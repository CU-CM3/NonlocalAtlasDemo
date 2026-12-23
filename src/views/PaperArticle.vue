<script setup>
import { inject, provide, ref } from 'vue';
import PaperBody from '../components/PaperBody.vue';
import PaperContents from '../components/PaperContents.vue';
import PaperContext from '../components/PaperContext.vue';
import { targetProof } from '../kernel.js';
import { paperHref } from '../router/index.js';
import { paperGroupName } from '../paper-groups.js';

const { page, index } = defineProps( { page: Object, index: Object } );
const group = paperGroupName( page.paper );
const selection = ref( null );
const sections = new Map();
const params = new URLSearchParams( location.hash.split( '?' )[ 1 ] );
const kernel = inject( 'kernel', null );
const invalid = ref(
    params.has( 'proof' ) &&
        ( !page.claimId ||
            page.claimSection !== params.get( 'section' ) ||
            !targetProof( kernel, page.claimId )?.names.includes( params.get( 'proof' ) ) ),
);
if ( page.claimId ) {
    const section =
        page.claimSection ||
        ( page.theory.some( ( row ) => row.claim.id === page.claimId ) ? 'theory' : 'numerical' );
    sections.set( section, { id: page.claimId, section } );
}

// Preserve the route back to the map and the cached paper's independent scroll position.
function bookmark( item, declaration, closing = false ) {
    if ( closing && selection.value?.section !== item.section ) {
        const prior = sections.get( item.section );
        if ( prior?.id === item.id ) sections.set( item.section, item );
        return;
    }
    if ( item ) {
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
    if ( item ) return bookmark( item );
    sections.delete( section );
    const other = Array.from( sections.values() ).at( -1 );
    bookmark( other || null, other?.declaration );
}

provide( 'paperBookmark', bookmark );
</script>

<template>
    <PaperContents :page="page" :index="index" />
    <article class="paper-article" :data-tone="index.tones.get( group )">
        <p v-if="invalid" class="lean-address" role="alert">
            This paper link does not identify a checked declaration for that result version and
            section. Select a result below to view its evidence.
        </p>
        <PaperBody :page="page" :index="index" @select="select" />
        <PaperContext :page="page" :index="index" :selection="selection" />
    </article>
</template>
