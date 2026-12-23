import { createHash } from 'node:crypto';
import { readFile } from 'node:fs/promises';
import { fileURLToPath } from 'node:url';
import { defineConfig, normalizePath } from 'vite';
import vue from '@vitejs/plugin-vue';
import { publicData, readData, validate } from './scripts/model.mjs';
import { readCatalog } from './scripts/catalog.mjs';
import { readExternalChecks } from './scripts/external-checks.mjs';
import { leanModules } from './lean/atlas.mjs';
import { kernelBundle, catalogName, archiveName } from './scripts/kernel.mjs';
import { replayBundle } from './scripts/replications.mjs';
import { studyFile } from './src/numerical.js';

const src = normalizePath( fileURLToPath( new URL( './src', import.meta.url ) ) );
const lean = normalizePath( fileURLToPath( new URL( './lean', import.meta.url ) ) );
const kernel = normalizePath( fileURLToPath( new URL( './kernel', import.meta.url ) ) );
const defaultPort = 4175;

function escapeHtml( value ) {
    return value
        .replaceAll( '&', '&amp;' )
        .replaceAll( '"', '&quot;' )
        .replaceAll( '<', '&lt;' )
        .replaceAll( '>', '&gt;' );
}

// Development and production use the same validated, public records.
async function loadAtlas() {
    const atlas = publicData( await readData() );
    atlas.leanModules = await leanModules( atlas );
    const files = new Map();
    const bundle = kernelBundle( atlas );
    const replays = replayBundle( atlas );
    atlas.evidence.push( ...bundle.evidence, ...replays.evidence );
    files.set( studyFile, replays.body );
    validate( atlas );
    atlas.kernel = bundle.index;
    files.set( catalogName, bundle.catalog );
    files.set( archiveName, bundle.archive );
    const discovery = await readCatalog( atlas );
    atlas.externalChecks = await readExternalChecks( [ ...atlas.papers, ...discovery.papers ] );
    files.set( 'data/public.json', JSON.stringify( atlas, null, 2 ) + '\n' );
    files.set( 'data/discovery.json', JSON.stringify( discovery, null, 2 ) + '\n' );
    const experimentFile = 'data/experiment.json';
    const references = atlas.evidence.filter( ( record ) => record.url === './' + experimentFile );
    if ( references.length ) {
        const bytes = await readFile( src + '/' + experimentFile );
        const digest = createHash( 'sha256' ).update( bytes ).digest( 'hex' );
        for ( const record of references ) {
            if ( record.artifactSha256 && record.artifactSha256 !== digest ) {
                throw new Error( 'Experiment file hash differs from evidence ' + record.id );
            }
        }
        files.set( experimentFile, bytes );
    }
    const SHA256 = createHash( 'sha256' ).update( files.get( 'data/public.json' ) ).digest( 'hex' );
    return { files, metadata: { TITLE: atlas.title, DESCRIPTION: atlas.scope.topic, SHA256 } };
}

function atlasData() {
    let site;
    return {
        name: 'atlas-data',
        async buildStart() {
            site = await loadAtlas();
        },
        transformIndexHtml( html ) {
            return html.replace( /__ATLAS_(TITLE|DESCRIPTION|SHA256)__/g, ( _, key ) =>
                escapeHtml( site.metadata[ key ] ),
            );
        },
        generateBundle() {
            for ( const [ fileName, source ] of site.files ) {
                this.emitFile( { type: 'asset', fileName, source } );
            }
        },
        configureServer( server ) {
            server.middlewares.use( ( request, response, next ) => {
                const name = request.url.split( '?' )[ 0 ].slice( 1 );
                if ( !site.files.has( name ) ) return next();
                response.setHeader(
                    'Content-Type',
                    name === archiveName ? 'application/zip' : 'application/json; charset=utf-8',
                );
                response.end( site.files.get( name ) );
            } );
        },
        async handleHotUpdate( { file, server } ) {
            if (
                !file.startsWith( src + '/data/' ) &&
                !file.startsWith( lean + '/' ) &&
                !file.startsWith( kernel + '/' )
            )
                return;
            site = await loadAtlas();
            server.ws.send( { type: 'full-reload' } );
            return [];
        },
    };
}

export default defineConfig( {
    base: './',
    plugins: [ vue(), atlasData() ],
    resolve: { alias: { '@': src } },
    optimizeDeps: { entries: [ 'index.html' ] },
    preview: { port: defaultPort },
    server: {
        host: '127.0.0.1',
        port: defaultPort,
        fs: {
            deny: [
                '.env',
                '.env.*',
                '*.{crt,pem}',
                '**/.git/**',
                '**/src/data/**',
                '**/lean/**',
                '**/kernel/**',
                '**/{docs,feed,tests,scripts,.preview}/**',
            ],
        },
        watch: { ignored: [ '**/feed/**', '**/.atlas-build-*/**', '**/.lake/**' ] },
    },
    build: {
        license: { fileName: 'THIRD_PARTY_LICENSES.md' },
        // WebKit can reuse a failed module preload even after a reload.
        // Let import() request the scripts. Vite still loads each view's CSS.
        modulePreload: false,
        rollupOptions: {
            output: {
                entryFileNames: 'assets/atlas.js',
                assetFileNames: 'assets/[name][extname]',
                chunkFileNames: 'assets/[name].js',
                manualChunks( id ) {
                    if ( id.includes( '/node_modules/three/' ) ) return 'three';
                    // Keep the shared formula renderer separate from the atlas readers.
                    if ( id === src + '/vendor/mathjax/tex-mml.mjs' ) return 'tex-mml';
                    // Both spatial views now use the Atlas year scale. Keep
                    // the existing shared chunk name independent of import order.
                    if ( id === src + '/year-axis.js' || id === src + '/space-navigation.js' )
                        return 'space-navigation';
                },
            },
        },
    },
} );
