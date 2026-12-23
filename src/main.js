import { createApp } from 'vue';
import App from './App.vue';
import { matchesDigest, validIndex } from './kernel.js';
import { checkInterior, isInteriorRecord, isStudyRecord, readStudies } from './numerical.js';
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
    const stamp = document.querySelector( 'meta[name="atlas-sha256"]' )?.content;
    const isLibrary = new URLSearchParams( location.search ).has( 'lean' );
    const canCheck = Boolean( globalThis.crypto?.subtle );
    if ( canCheck && !( await matchesDigest( bytes, stamp ) ) ) {
        createApp( ViewUnavailable, {
            name: 'atlas',
            help: 'The page and the result data do not match. Reload to get one consistent release.',
        } ).mount( '#app' );
        return;
    }
    const data = JSON.parse( new TextDecoder().decode( bytes ) );
    if ( !canCheck || !validIndex( data ) ) {
        if ( isLibrary ) {
            createApp( ViewUnavailable, {
                name: 'Lean library',
                help: canCheck
                    ? 'The Lean index is missing or belongs to another release. Reload this page.'
                    : 'Open the atlas over HTTPS to check the source files.',
                home: true,
            } ).mount( '#app' );
            return;
        }
        data.kernel = null;
        data.leanModules = {};
        data.evidence = ( data.evidence || [] ).filter(
            ( item ) => item.kind !== 'formal' && item.kind !== 'numerical',
        );
    }
    let replications = null;
    let interiorAvailable = false;
    if ( !isLibrary && canCheck && data.kernel ) {
        [ replications, interiorAvailable ] = await Promise.all( [
            readStudies( data, matchesDigest ).catch( () => null ),
            checkInterior( data, matchesDigest ).catch( () => false ),
        ] );
        data.evidence = data.evidence.filter(
            ( e ) =>
                ( replications || !isStudyRecord( e ) ) && ( interiorAvailable || !isInteriorRecord( e ) ),
        );
    }
    const Page = isLibrary ? ( await import( './views/KernelLibrary.vue' ) ).default : App;
    createApp( Page, { data } )
        .provide( 'kernel', data.kernel )
        .provide( 'kernelClaims', new Map( data.claims.map( ( claim ) => [ claim.id, claim ] ) ) )
        .provide( 'leanModules', data.leanModules )
        .provide( 'leanReading', new Map() )
        .provide( 'replications', replications )
        .provide( 'interiorAvailable', interiorAvailable )
        .provide( 'replayReading', new Map() )
        .mount( '#app' );
}

start().catch( ( error ) => {
    createApp( ViewUnavailable, {
        name: 'atlas',
        help: 'Check your connection and try again.',
    } ).mount( '#app' );
    console.error( error );
} );
