import { bibliography } from './bibliography.js';

export function download( filename, text, type ) {
    const link = document.createElement( 'a' );
    link.href = URL.createObjectURL( new Blob( [ text ], { type } ) );
    link.download = filename;
    link.click();
    setTimeout( () => URL.revokeObjectURL( link.href ), 1000 );
}

export function downloadJson( filename, value ) {
    download( filename, JSON.stringify( value, null, 2 ), 'application/json' );
}

export function downloadBibliography( papers ) {
    const name = papers.length === 1 ? papers[ 0 ].id : 'references';
    download( `atlas-${name}.bib`, bibliography( papers ), 'application/x-bibtex;charset=utf-8' );
}
