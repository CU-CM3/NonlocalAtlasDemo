import { computed, ref, shallowRef } from 'vue';
import { resultHref } from './result-search.js';

// Only store versioned identifiers. Always read statements and checks from the current atlas.
const keyOf = ( row ) => row.section + ':' + resultHref( row );
export const packetKey = Symbol( 'research packet' );

export function createPacketSelection( rows, key, getStorage = () => sessionStorage ) {
    const catalog = computed( () => new Map( rows.value.map( ( row ) => [ keyOf( row ), row ] ) ) );
    const selected = shallowRef( new Map() );
    const saved = computed( () => [ ...selected.value.values() ] );
    const temporary = ref( false );
    let storage;
    try {
        storage = getStorage();
        const keys = JSON.parse( storage.getItem( key ) || '[]' );
        if ( Array.isArray( keys ) ) {
            for ( const id of keys ) {
                const row = catalog.value.get( id );
                if ( row ) selected.value.set( id, row );
            }
        }
    } catch {
        temporary.value = !storage;
    }

    function update( next ) {
        selected.value = next;
        if ( !storage ) return;
        try {
            if ( next.size ) storage.setItem( key, JSON.stringify( [ ...next.keys() ] ) );
            else storage.removeItem( key );
            temporary.value = false;
        } catch {
            temporary.value = true;
        }
    }

    function toggle( row ) {
        const id = keyOf( row );
        const next = new Map( selected.value );
        if ( !next.delete( id ) ) {
            const current = catalog.value.get( id );
            if ( !current ) return;
            next.set( id, current );
        }
        update( next );
    }

    // Resolve the selection against this atlas and save the entire merge in one write.
    function add( additions ) {
        const next = new Map( selected.value );
        for ( const row of additions ) {
            const id = keyOf( row );
            const current = catalog.value.get( id );
            if ( current ) next.set( id, current );
        }
        if ( next.size !== selected.value.size ) update( next );
    }

    function previewMatches( matches ) {
        const additions = [];
        const existing = [];
        for ( const row of matches ) {
            const target = selected.value.has( keyOf( row ) ) ? existing : additions;
            target.push( row );
        }
        return { additions, existing };
    }
    return {
        saved,
        temporary,
        toggle,
        add,
        previewMatches,
        has: ( row ) => selected.value.has( keyOf( row ) ),
        clear: () => update( new Map() ),
    };
}
