import { paperGroupName, paperGroupTones } from '../paper-groups.js';
import { groupReading } from '../paper-group-connections.js';
import { normalizeDoi } from '../discovery.js';
import { contributions } from '../contributions.js';
import { resultKey } from '../search-location.js';
import {
    connectionName,
    groupConnections,
    pairKey,
    paperConnections,
    relationTypes,
} from '../paper-relations.js';

export function paperHref( id, claimId, section, proof ) {
    const path = '#paper/' + encodeURIComponent( id );
    if ( !claimId ) return path;
    const claim = path + '/' + encodeURIComponent( claimId );
    if ( !section ) return claim;
    const target = claim + '?section=' + encodeURIComponent( section );
    return proof ? target + '&proof=' + encodeURIComponent( proof ) : target;
}

export function readerHref( id ) {
    return id ? '#reader/' + encodeURIComponent( id ) : '#reader';
}

export function linkHref( id ) {
    return '#link/' + encodeURIComponent( id );
}

export function locateHref( id ) {
    return '#map/paper/' + encodeURIComponent( id );
}

// Keep the star map and its data model in the optional Galaxy chunk.
export const galaxyHome = '#galaxy';

export function galaxyHref( ...parts ) {
    return [ galaxyHome, ...parts.map( encodeURIComponent ) ].join( '/' );
}

export function galaxyResultHref( kind, first, second, option = 1, stop ) {
    const address = ( row ) => [ row.claim.paperId, row.section, row.claim.id ];
    const endpoints = [ first, second ].filter( Boolean ).flatMap( address );
    const orbit = stop === undefined ? [] : [ 'orbit', stop + 1 ];
    return galaxyHref( kind, ...orbit, ...endpoints, ...( option === 1 ? [] : [ option ] ) );
}

export function isGalaxy( hash ) {
    return hash === galaxyHome || hash.startsWith( galaxyHome + '/' );
}

export function isPathReader( hash ) {
    return hash === '#paths' || hash.startsWith( '#paths/' );
}

// Codes on the diagram can change when a paper gains a result. Use the
// version and section to reopen exactly the two requested endpoints.
export function pathReaderHref( first, second, option = 1, focus ) {
    const result = ( row ) => '/' + row.section + '/' + encodeURIComponent( row.claim.id );
    if ( !first ) return '#paths';
    const start = '#paths' + result( first );
    if ( !second ) return start;
    const at = focus ? '?at=' + encodeURIComponent( resultKey( focus ) ) : '';
    return start + result( second ) + ( option === 1 ? '' : '/' + option ) + at;
}

export function mentionHref( from, to, landed = false ) {
    return galaxyHref(
        'mentions',
        ...( landed ? [ 'land' ] : [] ),
        from.claim.paperId,
        from.section,
        from.claim.id,
        to.section,
        to.claim.id,
    );
}

export function readLocatedPaper( hash, items ) {
    const match = /^#map\/paper\/([^/?#]+)$/.exec( hash );
    if ( !match ) return;
    try {
        const item = items.get( decodeURIComponent( match[ 1 ] ) );
        if ( item?.kind === 'paper' ) return item.id;
    } catch {
        // Ignore an incomplete percent escape in a pasted link.
    }
}

export function comparisonHref( first, second ) {
    const path = ( row ) => row.section + '/' + encodeURIComponent( row.claim.id );
    return '#compare/' + path( first ) + '/' + path( second );
}

// A paper can have both results. In that case show their actual
// separation, with both building codes on the same globe.
export function comparisonGalaxyHref( first, second ) {
    const a = first.claim.paperId,
        b = second.claim.paperId;
    const results = [ first.section, first.claim.id, second.section, second.claim.id ];
    return a === b
        ? galaxyHref( 'distance', a, ...results )
        : galaxyHref( 'compare', a, b, ...results );
}

// A pair of group names survives changes in layout and orientation. Include the
// filters so that a shared page contains exactly the links counted on the map.
export function groupHref( { first, second }, secondary, enabled ) {
    const filters = new URLSearchParams();
    if ( !secondary ) filters.set( 'scope', 'core' );
    const types = Object.keys( relationTypes ).filter( ( type ) => enabled.has( type ) );
    if ( types.length < Object.keys( relationTypes ).length ) filters.set( 'types', types.join( ',' ) );
    return (
        '#groups/' +
        [ first, second ].map( encodeURIComponent ).join( '/' ) +
        ( filters.size ? '?' + filters : '' )
    );
}

export function createPageIndex( data ) {
    const items = new Map();
    for ( const [ rows, kind ] of [
        [ data.papers, 'paper' ],
        [ data.tasks, 'task' ],
        [ data.claims, 'claim' ],
    ] ) {
        for ( const item of rows ) items.set( item.id, { ...item, kind } );
    }
    const external = new Map();
    const sources = ( data.externalChecks ?? [] ).map(
        ( { project, url, updatedAt, manual, records } ) => {
            for ( const { doi, ...record } of records ) {
                const key = normalizeDoi( doi );
                if ( !external.has( key ) ) external.set( key, [] );
                external.get( key ).push( { project, ...record } );
            }
            return { project, url, updatedAt, manual };
        },
    );
    const checksFor = ( paper ) => external.get( normalizeDoi( paper.doi ) ) ?? [];
    const links = paperConnections( data );
    const byId = new Map( links.map( ( link ) => [ link.id, link ] ) );
    const pairs = groupConnections( links );
    const connections = new Map(
        data.papers.map( ( paper ) => [ paper.id, { incoming: [], outgoing: [], related: [] } ] ),
    );
    for ( const link of links ) {
        const citation = link.type === 'citation';
        connections.get( link.from )[ citation ? 'outgoing' : 'related' ].push( link );
        connections.get( link.to )[ citation ? 'incoming' : 'related' ].push( link );
    }

    function paperPage( paper, claimId ) {
        const bibliography = {
            total: paper.referenceCount,
            url: paper.referenceSource || paper.citationSource,
            crossref: !paper.referenceSource && !!paper.citationSource,
        };
        return {
            kind: 'paper',
            title: paper.shortTitle,
            paper,
            claimId,
            bibliography,
            ...contributions( data, paper.id ),
            ...connections.get( paper.id ),
        };
    }

    function linkPage( link ) {
        const others = pairs.get( pairKey( link ) ).filter( ( row ) => row !== link );
        return {
            kind: 'link',
            title: connectionName( link, items ),
            link,
            endpoints: [ items.get( link.from ), items.get( link.to ) ],
            supporting: others.filter( ( row ) => link.edgeIds.includes( row.id ) ),
            parallel: others.filter( ( row ) => !link.edgeIds.includes( row.id ) ),
            checks: data.audits.filter(
                ( audit ) => audit.targetType === 'edge' && audit.targetId === link.id,
            ),
        };
    }

    function groupPage( first, second, filters ) {
        if ( !first || !second || first === second ) return;
        const types = filters.get( 'types' )?.split( ',' );
        const core = filters.get( 'scope' ) === 'core';
        const rows = links.filter( ( link ) => {
            if ( types && !types.includes( link.type ) ) return false;
            const from = items.get( link.from );
            const to = items.get( link.to );
            if ( core && ( from.tier !== 'core' || to.tier !== 'core' ) ) return false;
            const a = paperGroupName( from );
            const b = paperGroupName( to );
            return ( a === first && b === second ) || ( a === second && b === first );
        } );
        if ( !rows.length ) return;
        const reading = groupReading( rows, data.groupNotes, items );
        return {
            kind: 'groups',
            first,
            second,
            ...reading,
            count: rows.length,
            filtered: core || !!types,
        };
    }

    function comparisonPage( parts ) {
        const unavailable = { kind: 'comparison', title: 'Comparison unavailable' };
        if ( parts.length !== 5 ) return unavailable;
        const [ , firstSection, firstId, secondSection, secondId ] = parts;
        if ( firstSection === secondSection && firstId === secondId ) return unavailable;
        const results = [];
        for ( const [ section, id ] of [
            [ firstSection, firstId ],
            [ secondSection, secondId ],
        ] ) {
            if ( section !== 'theory' && section !== 'numerical' ) return unavailable;
            const claim = items.get( id );
            if ( claim?.kind !== 'claim' ) return unavailable;
            const paper = items.get( claim.paperId );
            const rows = contributions( data, paper.id )[ section ];
            const row = rows.find( ( item ) => item.claim.id === id );
            if ( !row ) return unavailable;
            results.push( {
                ...row,
                section,
                paper,
                external: checksFor( paper ),
            } );
        }
        const key = pairKey( { from: results[ 0 ].paper.id, to: results[ 1 ].paper.id } );
        return {
            kind: 'comparison',
            title: 'Compare results',
            results,
            links: pairs.get( key ) || [],
        };
    }

    function resolve( hash ) {
        if ( isPathReader( hash ) ) return { kind: 'paths', title: 'Result paths', hash };
        const [ path, query ] = hash.slice( 1 ).split( '?' );
        let parts;
        try {
            parts = path.split( '/' ).map( decodeURIComponent );
        } catch {
            if ( path.startsWith( 'compare/' ) ) return comparisonPage( [] );
            return;
        }
        const [ kind, id, target ] = parts;
        if ( kind === 'reader' ) {
            const start = id ?? data.papers[ 0 ]?.id;
            if ( parts.length > 2 || items.get( start )?.kind !== 'paper' ) return;
            return { kind, title: 'All papers', start };
        }
        if ( kind === 'compare' ) return comparisonPage( parts );
        if ( kind === 'groups' ) return groupPage( id, target, new URLSearchParams( query ) );
        if ( kind === 'link' ) {
            const link = byId.get( id );
            return link && linkPage( link );
        }
        // Keep old paper, claim and evidence bookmarks usable.
        const item = items.get( kind === 'paper' ? id : kind );
        if ( !item ) return;
        const paper = item.kind === 'paper' ? item : items.get( item.paperId );
        let claimId = item.kind === 'claim' ? item.id : undefined;
        const result = items.get( target );
        if ( kind === 'paper' && result?.kind === 'claim' && result.paperId === paper.id )
            claimId = target;
        if ( !claimId && ( id === '2' || kind.endsWith( '-evidence' ) ) ) {
            // Old evidence tabs had no version selector. A co-listed revision can sort
            // before the previous evidence, but opening it requires an explicit choice.
            const revisions = new Set(
                ( data.edges || [] )
                    .filter( ( edge ) => edge.kind === 'repairs' && items.has( edge.to ) )
                    .map( ( edge ) => edge.from ),
            );
            claimId = data.evidence.find(
                ( e ) => items.get( e.claimId )?.paperId === paper.id && !revisions.has( e.claimId ),
            )?.claimId;
        }
        const page = paperPage( paper, claimId );
        if ( kind === 'paper' && ( parts.length > 3 || ( target && target !== claimId ) ) ) {
            // Keep the paper open. A newer revision always requires a separate selection.
            page.invalidTarget = true;
            page.claimId = undefined;
            const version = parts.length === 3 && /^(.+)@([1-9]\d*)$/.exec( target );
            if ( version ) {
                const replacements = [];
                for ( const key of [ 'theory', 'numerical' ] ) {
                    for ( const { claim } of page[ key ] ) {
                        if (
                            claim.id === version[ 1 ] + '@' + claim.version &&
                            claim.version > Number( version[ 2 ] )
                        )
                            replacements.push( { id: claim.id, section: key } );
                    }
                }
                if ( replacements.length === 1 ) page.alternative = replacements[ 0 ];
            }
            return page;
        }
        const section = new URLSearchParams( query ).get( 'section' );
        if (
            [ 'theory', 'numerical' ].includes( section ) &&
            page[ section ].some( ( row ) => row.claim.id === claimId )
        )
            page.claimSection = section;
        return page;
    }

    return { items, links, resolve, sources, checksFor, tones: paperGroupTones( data.papers ) };
}
