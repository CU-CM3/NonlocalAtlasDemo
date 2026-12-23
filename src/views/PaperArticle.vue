<script setup>
import { provide, ref } from 'vue';
import PaperBody from '../components/PaperBody.vue';
import PaperContents from '../components/PaperContents.vue';
import PaperContext from '../components/PaperContext.vue';
import { paperHref } from '../router/index.js';
import { paperGroupName } from '../paper-groups.js';

const { page, index } = defineProps( { page: Object, index: Object } );
const group = paperGroupName( page.paper );
const selection = ref( null );
const sections = new Map();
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
        <PaperBody :page="page" :index="index" @select="select" />
        <PaperContext :page="page" :index="index" :selection="selection" />
    </article>
</template>
