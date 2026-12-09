import { paperGroupName, paperGroupTones } from '../paper-groups.js';
import { groupReading } from '../paper-group-connections.js';
import { contributions } from '../contributions.js';
import {
    connectionName,
    groupConnections,
    pairKey,
    paperConnections,
    relationTypes,
} from '../paper-relations.js';

export function paperHref( id, claimId ) {
    return '#paper/' + encodeURIComponent( id ) + ( claimId ? '/' + encodeURIComponent( claimId ) : '' );
}

export function linkHref( id ) {
    return '#link/' + encodeURIComponent( id );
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

    function resolve( hash ) {
        const [ path, query ] = hash.slice( 1 ).split( '?' );
        let parts;
        try {
            parts = path.split( '/' ).map( decodeURIComponent );
        } catch {
            return;
        }
        const [ kind, id, target ] = parts;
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
            claimId = data.evidence.find(
                ( e ) => items.get( e.claimId )?.paperId === paper.id,
            )?.claimId;
        }
        return paperPage( paper, claimId );
    }

    return { items, links, resolve, tones: paperGroupTones( data.papers ) };
}
