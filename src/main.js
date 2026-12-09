import { createApp } from 'vue';
import './vendor/autoform/project-map-layout.js';
import './vendor/autoform/project-map-local.js';
import App from './App.vue';
import './assets/main.css';
import './assets/interactive.css';
import './assets/reading.css';
import './assets/network.css';
import './assets/reader-detail.css';

async function start() {
    const response = await fetch( './data/public.json' );
    if ( !response.ok ) throw new Error( 'Cannot load the atlas data.' );
    const data = await response.json();
    createApp( App, { data } ).mount( '#app' );
}

start().catch( ( error ) => {
    const message = document.querySelector( '#app .atlas-loading' );
    message.setAttribute( 'role', 'alert' );
    message.textContent =
        'Cannot open the atlas. Use “npm run dev” in the project folder to preview the atlas.';
    console.error( error );
} );
