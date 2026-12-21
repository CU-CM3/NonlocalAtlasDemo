import { defineAsyncComponent, h } from 'vue';
import ViewUnavailable from './components/ViewUnavailable.vue';

// A stylesheet that failed to load can be marked as loaded on a second
// import. Reuse the fallback across view changes until the page reloads.
function view( name, load, options = {} ) {
    const position = options.map ? 'network-empty' : 'atlas-loading';
    const fallback = () => h( ViewUnavailable, { name, ...options } );
    return defineAsyncComponent( {
        loader: () => load().catch( () => fallback ),
        loadingComponent: () =>
            h( 'p', { class: position, role: 'status' }, 'Loading the ' + name + '…' ),
    } );
}

export const AtlasPage = view( 'page', () => import( './views/AtlasPage.vue' ), { home: true } );
export const ResearchMap = view( 'research map', () => import( './views/ResearchMap.vue' ) );
export const WorkflowPanel = view( 'workflow', () => import( './views/WorkflowPanel.vue' ) );
export const ResearchPacket = view(
    'research packet',
    () => import( './components/ResearchPacket.vue' ),
);
export const ResultMatrix = view( 'matrix', () => import( './components/ResultMatrix.vue' ), {
    help: 'Select List to see the same results.',
} );
export const PaperGalaxy = view( 'galaxy', () => import( './galaxy/PaperGalaxy.vue' ), {
    map: true,
    home: true,
} );

// The 3D guide and scene share one module and stylesheet.
let space;
const loadSpace = () => ( space ??= import( './components/PaperSpace.vue' ) );
export const PaperSpace = view( '3D view', loadSpace, {
    map: true,
    help: 'Select 2D to return to the map.',
} );
export const SpaceGuide = defineAsyncComponent( () =>
    loadSpace().then(
        ( module ) => module.SpaceGuide,
        () => () => null,
    ),
);
