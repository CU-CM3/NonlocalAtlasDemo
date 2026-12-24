import { canonicalDeclaration } from './kernel.js';
import { confidenceLabels } from './contributions.js';

const paths = { discovery: '#papers', results: '#results', resultMap: '#map/results' };
export const emptyFilters = { query: '', section: '', status: '', checkedOnly: false };
export const connectionLabels = {
    path: 'With a result path',
    mention: 'Text mentions',
    cross: 'Cross-paper links',
    none: 'No recorded path',
};

// Keep existing links to the cross-paper matrix valid.
export function connectionChoice( { linkedOnly, connection } ) {
    if ( linkedOnly ) return 'cross';
    return Object.hasOwn( connectionLabels, connection ) ? connection : '';
}

export function connectionFilters( value ) {
    if ( value === 'cross' ) return { linkedOnly: true };
    return Object.hasOwn( connectionLabels, value ) ? { connection: value } : {};
}

export function describeResultFilters( filters ) {
    const labels = [
        filters.query.trim() && '“' + filters.query.trim() + '”',
        filters.area,
        filters.section && ( filters.section === 'theory' ? 'Theory' : 'Numerical' ),
        confidenceLabels[ filters.status ],
        filters.checkedOnly && 'Papers with external checks',
        filters.leanOnly && 'With Lean evidence',
        connectionLabels[ connectionChoice( filters ) ],
    ];
    return labels.filter( Boolean ).join( ' · ' ) || 'All results';
}

// A matrix selection refers to a specific version. The short display code
// can change if another result is inserted earlier in the paper.
export function resultKey( { section, claim } ) {
    return section + '/' + claim.id;
}

export function matrixHref( row, filters = emptyFilters, proof = '' ) {
    return searchHref( 'results', filters, { focus: row && resultKey( row ), proof } );
}

// All map views open the same theory grid, independent of the last search.
export const theoremMatrixHref = matrixHref( null, { section: 'theory' } );

export function searchHref( mode, filters = emptyFilters, matrix ) {
    const path = paths[ mode ];
    if ( !path ) return '';
    const params = new URLSearchParams();
    if ( filters.query ) params.set( 'q', filters.query );
    if ( mode !== 'discovery' ) {
        if ( filters.area ) params.set( 'area', filters.area );
        if ( filters.section ) params.set( 'section', filters.section );
        if ( filters.status ) params.set( 'status', filters.status );
        if ( filters.leanOnly ) params.set( 'withLean', '1' );
    }
    if ( filters.checkedOnly ) params.set( 'external', '1' );
    if ( mode !== 'discovery' ) {
        const choice = connectionChoice( filters );
        if ( choice === 'cross' ) params.set( 'linked', '1' );
        else if ( choice ) params.set( 'connection', choice );
    }
    if ( mode === 'results' && matrix ) {
        params.set( 'view', 'matrix' );
        if ( matrix.focus ) params.set( 'focus', matrix.focus );
        if ( matrix.proof ) params.set( 'proof', matrix.proof );
    }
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
    const area = mode !== 'discovery' && params.get( 'area' );
    const connection = params.get( 'linked' ) === '1' ? 'cross' : params.get( 'connection' );
    return {
        mode,
        ...( mode === 'results' && params.get( 'view' ) === 'matrix'
            ? {
                  matrix: {
                      focus: params.get( 'focus' ) || '',
                      ...( params.has( 'proof' )
                          ? {
                                proof:
                                    ( params.getAll( 'proof' ).length === 1 &&
                                        params.getAll( 'focus' ).length === 1 &&
                                        canonicalDeclaration( params.get( 'proof' ) ) ) ||
                                    '-',
                            }
                          : {} ),
                  },
              }
            : {} ),
        filters: {
            ...( area ? { area } : {} ),
            ...( mode !== 'discovery' && connectionFilters( connection ) ),
            ...( mode !== 'discovery' && params.get( 'withLean' ) === '1' ? { leanOnly: true } : {} ),
            query: params.get( 'q' ) || '',
            checkedOnly: params.get( 'external' ) === '1',
            section:
                mode !== 'discovery' && [ 'theory', 'numerical' ].includes( section ) ? section : '',
            status: mode !== 'discovery' && Object.hasOwn( confidenceLabels, status ) ? status : '',
        },
    };
}
