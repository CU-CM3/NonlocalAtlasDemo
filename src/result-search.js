import { matchesAddress, resultAddress, searchable } from './catalog.js';
import { paperResults, resultRecord } from './research-tools.js';
import { normalizeDoi } from './discovery.js';
import { connectionChoice, resultKey, searchHref } from './search-location.js';
import { resultConnections } from './paper-relations.js';
import { textMentions } from './galaxy/mentions.js';
import { paperGroupName } from './paper-groups.js';
import {
    comparisonHref,
    galaxyResultHref,
    linkHref,
    mentionHref,
    paperHref,
    pathReaderHref,
} from './router/index.js';

export const resultRowsKey = Symbol( 'Atlas results' );

// Index the same versions and corrections that the paper page displays.
export function indexResults( data, index ) {
    const rows = [];
    const papers = new Map();
    for ( const paper of data.papers ) {
        const start = rows.length;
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
        for ( const {
            section,
            claim,
            code,
            numbering,
            status,
            reviews,
            evidence,
            lean,
        } of paperResults( page ) ) {
            const text = [];
            function add( name, value, label = name ) {
                if ( value ) text.push( { name, label, value, key: searchable( value ) } );
            }
            add( 'Result', claim.id, 'Result ID' );
            add( 'Result', numbering.label, 'Result number' );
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
                add( 'Review', review.independentResult, 'Independent result' );
                for ( const step of review.calculation || [] )
                    add( 'Review', step, 'Supporting calculation' );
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
            if ( section === 'theory' && lean?.kind ) {
                add( 'Lean', 'Lean · ' + lean.label, 'Lean scope' );
                for ( const declaration of lean.declarations )
                    add( 'Lean', declaration.name, 'Lean declaration' );
            }
            add( 'Location', claim.locator );
            rows.push( {
                paper,
                claim,
                section,
                code,
                numbering,
                status,
                reviews,
                evidence,
                lean,
                external,
                text,
            } );
        }
        papers.set( paper.id, rows.slice( start ) );
    }
    // The same source record must name a result in each paper. Store keys
    // instead of reciprocal row references so the index stays serializable.
    const { byResult } = resultConnections( index.links, ( id ) => papers.get( id ) );
    for ( const [ row, { targets } ] of byResult ) {
        row.hasPath = true;
        row.related = rows
            .filter( ( target ) => targets.has( target ) )
            .map( ( target ) => ( { key: resultKey( target ), links: targets.get( target ) } ) );
    }
    // Index both ends of a passage for searches. Keep its original direction
    // and the exact versions, even when the other end is outside the filter.
    for ( const sites of papers.values() ) {
        for ( const { from, to, ...detail } of textMentions( sites ) ) {
            const record = { ...detail, from: resultKey( from ), to: resultKey( to ) };
            for ( const site of [ from, to ] ) {
                site.hasPath = true;
                site.mentions ||= [];
                site.mentions.push( record );
            }
        }
    }
    return rows;
}

// Return a passage once, from its author, with both versions in the view.
export function mentionsIn( rows ) {
    const byKey = new Map( rows.map( ( row ) => [ resultKey( row ), row ] ) );
    const mentions = [];
    for ( const [ key, from ] of byKey ) {
        for ( const record of from.mentions || [] ) {
            const to = byKey.get( record.to );
            if ( record.from === key && to ) mentions.push( { ...record, from, to } );
        }
    }
    return mentions;
}

export function findResults( rows, filters ) {
    const { query = '', area, section, status, checkedOnly } = filters;
    const connection = connectionChoice( filters );
    const term = normalizeDoi( query );
    const doi = /^10\.\d{4,9}\/\S+$/.test( term );
    const address = doi
        ? {}
        : resultAddress(
              term,
              ( id ) => rows.find( ( row ) => row.paper.id.toLowerCase() === id )?.paper.id,
          );
    const { paperId, code, text, label, claimId } = address;
    // Quoting an ID such as "P1" keeps it available as a mathematical term.
    const keywords = paperId && text ? paperId + ' ' + text : term.replace( /^"(.+)"$/, '$1' );
    const words =
        doi || label || claimId || code || ( paperId && !text )
            ? []
            : [ ...new Set( searchable( keywords ).split( /\s+/ ).filter( Boolean ) ) ];
    const matches = [];
    for ( const row of rows ) {
        if ( area && paperGroupName( row.paper ) !== area ) continue;
        if ( section && section !== row.section ) continue;
        if ( status && status !== row.status ) continue;
        if ( filters.leanOnly && ( row.section !== 'theory' || !row.lean?.kind ) ) continue;
        if ( checkedOnly && !row.external.length ) continue;
        if ( connection === 'cross' && !row.related?.length ) continue;
        if ( connection === 'path' && !row.hasPath ) continue;
        if ( connection === 'mention' && !row.mentions?.length ) continue;
        if ( connection === 'none' && row.hasPath ) continue;
        if ( doi && normalizeDoi( row.paper.doi ) !== term ) continue;
        if ( !matchesAddress( row, address ) ) continue;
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

export function resultHref( { claim, section, lean }, declaration ) {
    const proof = lean?.declarations?.some( ( item ) => item.name === declaration ) ? declaration : '';
    return paperHref(
        claim.paperId,
        claim.id,
        proof || claim.claimKind === 'mixed' ? section : undefined,
        proof,
    );
}

export function countResultsByPaper( matches ) {
    const counts = new Map();
    for ( const { paper } of matches ) counts.set( paper.id, ( counts.get( paper.id ) || 0 ) + 1 );
    return counts;
}

// A result can keep its diamond when a filter hides every partner. Count
// and export a pair only once, with both versions present in this view.
export function resultPairs( matches ) {
    const seen = new Map();
    const pairs = [];
    for ( const second of matches ) {
        if ( !second.related?.length ) continue;
        for ( const { key, links } of second.related ) {
            const first = seen.get( key );
            if ( first ) pairs.push( { first, second, links } );
        }
        seen.set( resultKey( second ), second );
    }
    return pairs;
}

export function exportResults( matches, filters, base, matrix ) {
    const address = ( href ) => new URL( href, base ).href;
    const papers = new Map();
    const results = matches.map( ( row ) => {
        const { paper, external } = row;
        const { id, title, authors, year, doi, journal } = paper;
        papers.set( id, { id, title, authors, year, doi, journal, externalChecks: external } );
        return {
            ...resultRecord( row, base ),
            atlasUrl: address( resultHref( row ) ),
        };
    } );
    const pairs = resultPairs( matches ).map( ( { first, second, links } ) => ( {
        results: [ first, second ].map( ( { paper, code, section, claim } ) => ( {
            paperId: paper.id,
            code,
            section,
            claimId: claim.id,
        } ) ),
        sourceRecords: links.map( ( { id, type, from, to } ) => ( {
            id,
            type,
            from,
            to,
            atlasUrl: address( linkHref( id ) ),
        } ) ),
        comparisonUrl: address( comparisonHref( first, second ) ),
        galaxyUrl: address( galaxyResultHref( 'linked', first, second ) ),
        pathUrl: address( pathReaderHref( first, second ) ),
    } ) );
    return {
        filters,
        resultPairs: pairs,
        textMentions: mentionsIn( matches ).map( ( { from, to, number, quotes } ) => ( {
            from: resultKey( from ),
            to: resultKey( to ),
            number,
            quotes,
            galaxyUrl: address( mentionHref( from, to ) ),
            pathUrl: address( pathReaderHref( from, to ) ),
        } ) ),
        searchUrl: address( searchHref( 'results', filters, matrix ) ),
        mapUrl: address( searchHref( 'resultMap', filters ) ),
        papers: [ ...papers.values() ],
        results,
    };
}
