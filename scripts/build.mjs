import { createHash } from 'node:crypto';
import {
    copyFile,
    lstat,
    mkdir,
    mkdtemp,
    readdir,
    readFile,
    rename,
    rm,
    writeFile,
} from 'node:fs/promises';
import path from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { publicDiscovery } from '../web/discovery.js';
import { publicData, readData } from './model.mjs';

export const root = fileURLToPath( new URL( '../', import.meta.url ) );
export const dist = path.join( root, 'dist' );

export const webFiles = [
    'index.html',
    'favicon.svg',
    'styles.css',
    'interactive.css',
    'network.css',
    'reading.css',
    'reader-detail.css',
    'start.js',
    'app.js',
    'discovery.js',
    'discovery-view.js',
    'evidence-reader.js',
    'experiment.js',
    'graph-adapter.js',
    'map-geometry.js',
    'item-inspector.js',
    'paper-groups.js',
    'paper-group-connections.js',
    'paper-network.js',
    'paper-relations.js',
    'reading.js',
    'reading-window.js',
    'THIRD_PARTY_NOTICES.txt',
    'vendor/autoform/LICENSE',
    'vendor/autoform/project-map-layout.js',
    'vendor/autoform/project-map-local.js',
    'vendor/autoform/provenance.json',
    'vendor/mathjax/LICENSE',
    'vendor/mathjax/provenance.json',
    'vendor/mathjax/tex-mml.mjs',
];
export const outputFiles = [
    ...webFiles,
    'data/public.json',
    'data/discovery.json',
    'data/experiment.json',
].sort();

async function verifyLibrary( name ) {
    const directory = path.join( root, 'web/vendor', name );
    const provenance = JSON.parse( await readFile( path.join( directory, 'provenance.json' ), 'utf8' ) );
    for ( const file of provenance.files ) {
        const bytes = await readFile( path.join( directory, file.name ) );
        const actual = createHash( 'sha256' ).update( bytes ).digest( 'hex' );
        if ( actual !== file.sha256 ) throw new Error( 'Vendor hash mismatch: ' + file.name );
    }
    return provenance;
}

export async function verifyVendor() {
    const [ autoform ] = await Promise.all( [ 'autoform', 'mathjax' ].map( verifyLibrary ) );
    return autoform;
}

async function* listFiles( directory, relative = '' ) {
    const entries = await readdir( path.join( directory, relative ), { withFileTypes: true } );
    for ( const entry of entries ) {
        const name = path.posix.join( relative, entry.name );
        if ( entry.isDirectory() ) {
            yield* listFiles( directory, name );
        } else if ( entry.isFile() ) {
            yield name;
        } else {
            throw new Error( 'Unexpected file type in website output: ' + name );
        }
    }
}

export async function checkOutput( directory = dist ) {
    const expected = new Set( outputFiles );
    // A bare file protocol in a library is harmless. Match file URLs with a path or host.
    const privateMarker =
        /GIT_GUIDE|PRIVATE_CANARY|[A-Z]:[\\/]+Users[\\/]|file:\/\/(?=\/*[^/"'`\s])|sk-proj-[A-Za-z0-9]/i;

    for await ( const name of listFiles( directory ) ) {
        if ( !expected.delete( name ) ) throw new Error( 'Unexpected output file: ' + name );
        const source = await readFile( path.join( directory, name ), 'utf8' );
        if ( privateMarker.test( source ) ) throw new Error( 'Private marker in output: ' + name );
    }

    if ( expected.size ) throw new Error( 'Missing output files: ' + [ ...expected ].join( ', ' ) );
}

async function assemble( directory ) {
    const atlas = publicData( await readData() );
    const saved = await readFile( path.join( root, 'data/discovery.json' ), 'utf8' );
    const discovery = publicDiscovery( JSON.parse( saved ) );

    for ( const name of webFiles ) {
        const target = path.join( directory, name );
        await mkdir( path.dirname( target ), { recursive: true } );
        await copyFile( path.join( root, 'web', name ), target );
    }
    const dataDirectory = path.join( directory, 'data' );
    await mkdir( dataDirectory );
    for ( const [ filename, records ] of [
        [ 'public.json', atlas ],
        [ 'discovery.json', discovery ],
    ] ) {
        await writeFile(
            path.join( dataDirectory, filename ),
            JSON.stringify( records, null, 2 ) + '\n',
        );
    }
    await copyFile(
        path.join( root, 'data/experiment.json' ),
        path.join( dataDirectory, 'experiment.json' ),
    );
    return atlas;
}

async function installBuild( staging, previous ) {
    // Stage each build independently. If another process publishes first, retry the swap.
    for ( ;; ) {
        const target = await lstat( dist ).catch( ( error ) => {
            if ( error.code === 'ENOENT' ) return null;
            throw error;
        } );
        if ( target && !target.isDirectory() ) {
            throw new Error( 'Refusing to replace non-directory build target' );
        }

        if ( target ) {
            try {
                await rename( dist, previous );
            } catch ( error ) {
                if ( error.code === 'ENOENT' ) continue;
                throw error;
            }
        }

        try {
            await rename( staging, dist );
            return;
        } catch ( error ) {
            if ( error.code === 'ENOTEMPTY' || error.code === 'EEXIST' ) {
                // A complete concurrent build now occupies the target.
                if ( target ) await rm( previous, { recursive: true } );
                continue;
            }
            if ( target ) await rename( previous, dist );
            throw error;
        }
    }
}

export async function build() {
    await verifyVendor();
    const temporary = await mkdtemp( path.join( root, '.atlas-build-' ) );
    const staging = path.join( temporary, 'site' );
    const previous = path.join( temporary, 'previous' );
    try {
        await mkdir( staging );
        const atlas = await assemble( staging );
        await checkOutput( staging );
        await installBuild( staging, previous );
        console.log(
            `Built ${outputFiles.length} allowlisted files with ${atlas.papers.length} papers and ${atlas.claims.length} claims.`,
        );
    } finally {
        await rm( temporary, { recursive: true, force: true } );
    }
}

if ( process.argv[ 1 ] && import.meta.url === pathToFileURL( process.argv[ 1 ] ).href ) {
    await build();
}
