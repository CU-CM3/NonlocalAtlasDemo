import { createApp } from 'vue';
import App from './App.vue';
import LeanStep from './components/LeanStep.vue';
import ViewUnavailable from './components/ViewUnavailable.vue';
import './assets/main.css';
import './assets/interactive.css';
import './assets/reading.css';
import './assets/network.css';
import './assets/article.css';

async function start() {
    const response = await fetch( './data/public.json' );
    if ( !response.ok ) throw new Error( 'Cannot load the atlas data.' );
    const data = await response.json();
    createApp( App, { data } )
        .provide( 'leanModules', data.leanModules )
        .component( 'LeanStep', LeanStep )
        .mount( '#app' );
}

start().catch( ( error ) => {
    createApp( ViewUnavailable, {
        name: 'atlas',
        help: 'Check your connection and try again.',
    } ).mount( '#app' );
    console.error( error );
} );
