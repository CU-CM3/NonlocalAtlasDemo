import { searchable } from './catalog.js';
import { paperResults, resultRecord } from './research-tools.js';
import { normalizeDoi } from './discovery.js';
import { searchHref } from './search-location.js';
import { paperHref } from './router/index.js';

// Index the same versions and corrections that the paper page displays.
export function indexResults( data, index ) {
    const rows = [];
    for ( const paper of data.papers ) {
        const external = index.checksFor( paper );
        const citation = [
            paper.id,
            paper.title,
            paper.shortTitle,
            paper.doi,
            paper.year,
            ...paper.authors,
        ].join( ' ' );
        const page = index.resolve( paperHref( paper.id ) );
        for ( const { section, claim, status, reviews, evidence } of paperResults( page ) ) {
            const text = [];
            function add( name, value, label = name ) {
                if ( value ) text.push( { name, label, value, key: searchable( value ) } );
            }
            add( 'Result', claim.id, 'Result ID' );
            add( 'Result', claim.number, 'Result number' );
            add( 'Result', claim.title, 'Result title' );
            add( 'Paper', citation );
            add( 'Scope', claim.scope );
            add( 'Statement', claim.statement );
            claim.assumptions.forEach( ( value, i ) =>
                add( 'Assumptions', value, 'Assumption ' + ( i + 1 ) ),
            );
            const notes = claim.reviewNotes || [];
            for ( const note of notes ) add( 'Review', note );
            for ( const review of reviews ) {
                // Extraction reviews can repeat the claim's notes as one block.
                if ( review.notes !== notes.join( '\n' ) ) add( 'Review', review.notes );
                add( 'Review', review.scope, 'Review scope' );
            }
            for ( const { correction } of reviews ) {
                if ( !correction ) continue;
                add( 'Correction', correction.statement, 'Proposed statement' );
                correction.assumptions.forEach( ( value, i ) =>
                    add( 'Correction', value, 'Revised assumption ' + ( i + 1 ) ),
                );
                add( 'Correction', correction.reasoning, 'Correction reasoning' );
                add( 'Correction', correction.check, 'Correction check' );
            }
            for ( const item of evidence ) {
                add( 'Evidence', item.summary );
                add( 'Evidence', item.scope, 'Evidence scope' );
            }
            add( 'Location', claim.locator );
            rows.push( { paper, claim, section, status, reviews, evidence, external, text } );
        }
    }
    return rows;
}

export function findResults( rows, { query = '', section, status, checkedOnly } ) {
    const term = normalizeDoi( query );
    const doi = /^10\.\d{4,9}\/\S+$/.test( term );
    const resultId = !doi && /^\S+@\d+$/.test( term );
    const numbered = /^(theorem|lemma|corollary|proposition|example)\s+\d+(\.\d+)*$/.test( term );
    const words =
        doi || numbered || resultId
            ? []
            : [ ...new Set( searchable( term ).split( /\s+/ ).filter( Boolean ) ) ];
    const matches = [];
    for ( const row of rows ) {
        if ( section && section !== row.section ) continue;
        if ( status && status !== row.status ) continue;
        if ( checkedOnly && !row.external.length ) continue;
        if ( doi && normalizeDoi( row.paper.doi ) !== term ) continue;
        if ( resultId && row.claim.id.toLowerCase() !== term ) continue;
        if ( numbered && row.claim.number?.toLowerCase() !== term ) continue;
        const hits = words.map( ( word ) => row.text.find( ( field ) => field.key.includes( word ) ) );
        if ( hits.some( ( hit ) => !hit ) ) continue;
        const passages = words.length
            ? row.text.filter( ( field ) => words.some( ( word ) => field.key.includes( word ) ) )
            : [];
        const fields = [ ...new Set( passages.map( ( hit ) => hit.name ) ) ];
        const excerpt = hits.find( ( hit ) => ![ 'Result', 'Paper', 'Scope' ].includes( hit.name ) );
        matches.push( { ...row, fields, excerpt, words, passages } );
    }
    return matches;
}

// Keep each TeX expression intact. Normalize words only for matching, never for display.
export function matchSnippet( value, words ) {
    const tokens =
        value.match( /(?:\$\$[\s\S]*?\$\$|\\\[[\s\S]*?\\\]|\\\([\s\S]*?\\\)|\$[^$\n]+\$|\S)+/gu ) ||
        [];
    const parts = [];
    const context = 6;
    let cursor = 0;
    for ( const [ i, token ] of tokens.entries() ) {
        const key = searchable( token );
        if ( !words.some( ( word ) => key.includes( word ) ) ) continue;
        if ( i - cursor > ( cursor ? 2 * context : context ) ) {
            if ( cursor ) parts.push( { text: tokens.slice( cursor, cursor + context ).join( ' ' ) } );
            parts.push( { text: '…' } );
            cursor = i - context;
        }
        if ( cursor < i ) parts.push( { text: tokens.slice( cursor, i ).join( ' ' ) } );
        parts.push( { text: token, matched: true } );
        cursor = i + 1;
    }
    const end = Math.min( cursor + context, tokens.length );
    if ( end > cursor ) parts.push( { text: tokens.slice( cursor, end ).join( ' ' ) } );
    if ( end < tokens.length ) parts.push( { text: '…' } );
    return parts;
}

export function resultHref( { claim, section } ) {
    return paperHref( claim.paperId, claim.id, claim.claimKind === 'mixed' ? section : undefined );
}

export function countResultsByPaper( matches ) {
    const counts = new Map();
    for ( const { paper } of matches ) counts.set( paper.id, ( counts.get( paper.id ) || 0 ) + 1 );
    return counts;
}

export function exportResults( matches, filters, base ) {
    const papers = new Map();
    const results = matches.map( ( row ) => {
        const { paper, external } = row;
        const { id, title, authors, year, doi, journal } = paper;
        papers.set( id, { id, title, authors, year, doi, journal, externalChecks: external } );
        return {
            ...resultRecord( row, base ),
            atlasUrl: new URL( resultHref( row ), base ).href,
        };
    } );
    return {
        filters,
        searchUrl: new URL( searchHref( 'results', filters ), base ).href,
        mapUrl: new URL( searchHref( 'resultMap', filters ), base ).href,
        papers: [ ...papers.values() ],
        results,
    };
}
