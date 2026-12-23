import { readFile, writeFile } from 'node:fs/promises';
import { pathToFileURL } from 'node:url';
import { normalizeDoi } from '../src/discovery.js';
import { withdrawnDois } from './model.mjs';

const snapshot = new URL( '../src/data/catalog.json', import.meta.url );
const text = ( value ) => typeof value === 'string' && value.trim().length > 0;
const list = ( value ) => Array.isArray( value ) && value.every( text );

// Use the same field allowlist for the local import and the production build.
export function bibliography( rows ) {
    const seen = new Set();
    return rows.map( ( { title, authors, year, doi, journal, keywords } ) => {
        if (
            !text( title ) ||
            !text( journal ) ||
            !list( authors ) ||
            !list( keywords ) ||
            !Number.isInteger( year ) ||
            !text( doi ) ||
            !/^10\.\d{4,9}\/\S+$/.test( doi )
        )
            throw new Error( 'Invalid catalog entry' );
        const key = normalizeDoi( doi );
        if ( seen.has( key ) ) throw new Error( 'Duplicate DOI in catalog: ' + key );
        seen.add( key );
        return { title, authors, year, doi, journal, keywords };
    } );
}

export async function readCatalog( atlas ) {
    if ( atlas.scope.catalogSource !== 'NonlocalAtlas' ) return { catalogSize: 0, papers: [] };
    const rows = bibliography( JSON.parse( await readFile( snapshot, 'utf8' ) ) );
    const mapped = new Set( atlas.papers.map( ( paper ) => normalizeDoi( paper.doi ) ) );
    const candidates = rows.filter( ( paper ) => !withdrawnDois.has( normalizeDoi( paper.doi ) ) );
    const papers = candidates
        .filter( ( paper ) => !mapped.has( normalizeDoi( paper.doi ) ) )
        .map( ( paper ) => ( {
            ...paper,
            url: 'https://doi.org/' + paper.doi.split( '/' ).map( encodeURIComponent ).join( '/' ),
        } ) );
    return { catalogSize: candidates.length, papers };
}

// Only an explicit refresh needs the private NonlocalAtlas export.
if ( process.argv[ 1 ] && import.meta.url === pathToFileURL( process.argv[ 1 ] ).href ) {
    const feed = new URL( '../feed/NonlocalAtlas/papers.json', import.meta.url );
    const rows = bibliography( JSON.parse( await readFile( feed, 'utf8' ) ).papers );
    await writeFile( snapshot, JSON.stringify( rows, null, 2 ) + '\n' );
    console.log( 'Saved ' + rows.length + ' bibliographic records.' );
}
