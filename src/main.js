import { createApp } from 'vue';
import App from './App.vue';
import { matchesDigest, validIndex } from './kernel.js';
import ViewUnavailable from './components/ViewUnavailable.vue';
import './assets/main.css';
import './assets/interactive.css';
import './assets/reading.css';
import './assets/network.css';
import './assets/article.css';

async function start() {
    const response = await fetch( './data/public.json', { cache: 'no-cache' } );
    if ( !response.ok ) throw new Error( 'Cannot load the atlas data.' );
    const bytes = await response.arrayBuffer();
    const data = JSON.parse( new TextDecoder().decode( bytes ) );
    const stamp = document.querySelector( 'meta[name="atlas-sha256"]' )?.content;
    const isLibrary = new URLSearchParams( location.search ).has( 'lean' );
    if ( !validIndex( data ) || !( await matchesDigest( bytes, stamp ) ) ) {
        if ( isLibrary ) {
            createApp( ViewUnavailable, {
                name: 'Lean library',
                help: 'The Lean index is missing or belongs to another release. Reload this page.',
                home: true,
            } ).mount( '#app' );
            return;
        }
        data.kernel = null;
        data.leanModules = {};
        data.evidence = ( data.evidence || [] ).filter(
            ( item ) => !( item.kind === 'formal' && item.id?.startsWith( 'proof-' ) ),
        );
    }
    const Page = isLibrary ? ( await import( './views/KernelLibrary.vue' ) ).default : App;
    createApp( Page, { data } )
        .provide( 'kernel', data.kernel )
        .provide( 'kernelClaims', new Map( data.claims.map( ( claim ) => [ claim.id, claim ] ) ) )
        .provide( 'leanModules', data.leanModules )
        .provide( 'leanReading', new Map() )
        .mount( '#app' );
}

start().catch( ( error ) => {
    createApp( ViewUnavailable, {
        name: 'atlas',
        help: 'Check your connection and try again.',
    } ).mount( '#app' );
    console.error( error );
} );
