import { defineAsyncComponent, h } from 'vue';
import GuideBasics from './GuideBasics.vue';

// Load the full guide and its data export only on request. After a
// stylesheet failure, a second import can return an unstyled component.
// Keep the basic controls available across map changes in this tab.
export const GalaxyGuide = defineAsyncComponent( {
    loader: () =>
        import( './GalaxyGuide.vue' ).catch( () => () => h( GuideBasics, { unavailable: true } ) ),
    delay: 0,
    loadingComponent: GuideBasics,
} );
