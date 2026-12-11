import { confidenceLabels } from './contributions.js';

const paths = { discovery: '#papers', results: '#results', resultMap: '#map/results' };
export const emptyFilters = { query: '', section: '', status: '', checkedOnly: false };

export function describeResultFilters( filters ) {
    const labels = [
        filters.query.trim() && '“' + filters.query.trim() + '”',
        filters.section && ( filters.section === 'theory' ? 'Theory' : 'Numerical' ),
        confidenceLabels[ filters.status ],
        filters.checkedOnly && 'Papers with external checks',
    ];
    return labels.filter( Boolean ).join( ' · ' ) || 'All results';
}

export function searchHref( mode, filters = emptyFilters ) {
    const path = paths[ mode ];
    if ( !path ) return '';
    const params = new URLSearchParams();
    if ( filters.query ) params.set( 'q', filters.query );
    if ( mode !== 'discovery' ) {
        if ( filters.section ) params.set( 'section', filters.section );
        if ( filters.status ) params.set( 'status', filters.status );
    }
    if ( filters.checkedOnly ) params.set( 'external', '1' );
    return path + ( params.size ? '?' + params : '' );
}

export function readSearchLocation( hash ) {
    const start = hash.indexOf( '?' );
    const path = start < 0 ? hash : hash.slice( 0, start );
    const mode = Object.keys( paths ).find( ( key ) => paths[ key ] === path );
    if ( !mode ) return;
    const params = new URLSearchParams( start < 0 ? '' : hash.slice( start + 1 ) );
    const section = params.get( 'section' );
    const status = params.get( 'status' );
    return {
        mode,
        filters: {
            query: params.get( 'q' ) || '',
            checkedOnly: params.get( 'external' ) === '1',
            section:
                mode !== 'discovery' && [ 'theory', 'numerical' ].includes( section ) ? section : '',
            status: mode !== 'discovery' && Object.hasOwn( confidenceLabels, status ) ? status : '',
        },
    };
}
