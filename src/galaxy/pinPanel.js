import { shallowRef } from 'vue';

// Keep the result for the tab. After a failed stylesheet request a new
// import can resolve to a component without its styles on browser Back.
export const pinPanel = shallowRef();
let loading;
export function loadPinPanel() {
    loading ??= import( './PinnedLinks.vue' )
        .then( ( module ) => ( pinPanel.value = module.default ) )
        .catch( () => ( pinPanel.value = null ) );
    return loading;
}
