import { createHash } from 'node:crypto';
import { lstat, mkdir, mkdtemp, readdir, readFile, rename, rm } from 'node:fs/promises';
import path from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { build as buildVue } from 'vite';
import { studyFile, recordedStudy, isStudyRecord } from '../src/numerical.js';

export const root = fileURLToPath( new URL( '../', import.meta.url ) );
export const dist = path.join( root, 'dist' );

const notices = [
    'THIRD_PARTY_NOTICES.txt',
    'vendor/autoform/LICENSE',
    'vendor/autoform/provenance.json',
    'vendor/mathjax/LICENSE',
    'vendor/mathjax/provenance.json',
];
const experimentFile = 'data/experiment.json';
export const outputFiles = [
    ...notices,
    'index.html',
    'assets/atlas.js',
    'assets/AtlasPage.js',
    'assets/AtlasPage.css',
    'assets/LeanStep.js',
    'assets/LeanStep.css',
    'assets/KernelProof.js',
    'assets/KernelProof.css',
    'assets/KernelLibrary.js',
    'assets/KernelLibrary.css',
    'assets/BriefActions.js',
    'assets/BriefActions.css',
    'assets/PaperSpace.js',
    'assets/PaperSpace.css',
    'assets/PaperGalaxy.js',
    'assets/PaperGalaxy.css',
    'assets/PinnedLinks.js',
    'assets/PinnedLinks.css',
    'assets/GalaxyGuide.js',
    'assets/GalaxyGuide.css',
    'assets/nebula.webp',
    'assets/StarRenderer.js',
    'assets/three.js',
    'assets/space-navigation.js',
    'assets/ResearchMap.js',
    'assets/ResearchMap.css',
    'assets/ResearchPacket.js',
    'assets/ResearchPacket.css',
    'assets/ResultMatrix.js',
    'assets/ResultMatrix.css',
    'assets/ResultNotes.js',
    'assets/ResultNotes.css',
    'assets/VerificationKey.js',
    'assets/VerificationKey.css',
    'assets/tex-mml.js',
    'assets/path-reader.js',
    'assets/InteriorExperiment.js',
    'assets/InteriorExperiment.css',
    'assets/WorkflowPanel.js',
    'assets/item-inspector.js',
    'assets/index.css',
    'favicon.svg',
    'THIRD_PARTY_LICENSES.md',
    'data/public.json',
    'data/kernel.json',
    'data/NonlocalKernel.zip',
    'data/discovery.json',
    studyFile,
    experimentFile,
].sort();

async function verifyLibrary( name ) {
    const directory = path.join( root, 'public/vendor', name );
    const provenance = JSON.parse( await readFile( path.join( directory, 'provenance.json' ), 'utf8' ) );
    for ( const file of provenance.files ) {
        const base = file.name === 'LICENSE' ? directory : path.join( root, 'src/vendor', name );
        const bytes = await readFile( path.join( base, file.name ) );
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
    const body = await readFile( path.join( directory, 'data/public.json' ) );
    const atlas = JSON.parse( body.toString( 'utf8' ) );
    const mark = createHash( 'sha256' ).update( body ).digest( 'hex' );
    const html = await readFile( path.join( directory, 'index.html' ), 'utf8' );
    if ( !html.includes( 'name="atlas-sha256" content="' + mark + '"' ) )
        throw new Error( 'The HTML and the public index are from different builds' );
    if ( !atlas.evidence.some( ( evidence ) => evidence.url === './' + experimentFile ) )
        expected.delete( experimentFile );
    // A bare file protocol in a library is harmless. Match file URLs with a path or host.
    const privateMarker =
        /GIT_GUIDE|PRIVATE_CANARY|[A-Z]:[\\/]+Users[\\/]|file:\/\/(?=\/*[^/"'`\s])|sk-proj-[A-Za-z0-9]/i;

    for await ( const name of listFiles( directory ) ) {
        if ( !expected.delete( name ) ) throw new Error( 'Unexpected output file: ' + name );
        const bytes = await readFile( path.join( directory, name ) );
        if ( name === 'data/kernel.json' || name === 'data/NonlocalKernel.zip' ) {
            const digest = createHash( 'sha256' ).update( bytes ).digest( 'hex' );
            const expectedHash = name.endsWith( '.zip' )
                ? atlas.kernel.archiveSha256
                : atlas.kernel.catalogSha256;
            if ( expectedHash !== digest ) throw new Error( 'Kernel output mismatch: ' + name );
        }
        if ( name === studyFile ) {
            const digest = createHash( 'sha256' ).update( bytes ).digest( 'hex' );
            const results = JSON.parse( bytes.toString( 'utf8' ) ).results;
            const evidence = atlas.evidence.filter( isStudyRecord );
            if (
                evidence.length !== Object.keys( results ).length ||
                evidence.some(
                    ( e ) =>
                        !recordedStudy( e ) ||
                        e.artifactSha256 !== digest ||
                        results[ e.claimId ]?.grade !== recordedStudy( e ).grade,
                )
            )
                throw new Error( 'Numerical output mismatch' );
        }
        const source = bytes.toString( 'utf8' );
        if ( privateMarker.test( source ) ) throw new Error( 'Private marker in output: ' + name );
    }

    if ( expected.size ) throw new Error( 'Missing output files: ' + [ ...expected ].join( ', ' ) );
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
        await buildVue( { root, build: { outDir: staging, emptyOutDir: false } } );
        const atlas = await checkOutput( staging );
        await installBuild( staging, previous );
        console.log(
            `Built the atlas. Papers: ${atlas.papers.length}. Claims: ${atlas.claims.length}.`,
        );
    } finally {
        await rm( temporary, { recursive: true, force: true } );
    }
}

if ( process.argv[ 1 ] && import.meta.url === pathToFileURL( process.argv[ 1 ] ).href ) {
    await build();
}
