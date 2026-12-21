import { mentionsIn } from './result-search.js';
import { compareLinks, comparePlanets } from './galaxy/resultLinks.js';
import { buildResultGraph, resultPathFor } from './galaxy/resultPaths.js';
import { paperGroupName } from './paper-groups.js';
import { researchPacket } from './research-packet.js';
import { resultKey } from './search-location.js';
import {
    galaxyResultHref,
    isPathReader,
    linkHref,
    mentionHref,
    pathReaderHref,
} from './router/index.js';

const graphs = new WeakMap();

// Use the whole public catalog here. A filter in Find results must not hide
// a step, or change the meaning of a link copied from a result path.
export function readingGraph( rows ) {
    if ( graphs.has( rows ) ) return graphs.get( rows );
    const groups = new Map();
    const papers = new Map();
    const links = new Set();
    for ( const site of rows ) {
        const { paper } = site;
        if ( !papers.has( paper.id ) ) {
            const area = paperGroupName( paper );
            const planet = { id: paper.id, paper, sites: [] };
            if ( !groups.has( area ) ) groups.set( area, [] );
            groups.get( area ).push( planet );
            papers.set( paper.id, planet );
        }
        papers.get( paper.id ).sites.push( site );
        for ( const peer of site.related || [] ) {
            for ( const link of peer.links ) links.add( link );
        }
    }
    // Match the order of the systems and orbits, including ties in the year.
    const ordered = [ ...groups.values() ].flatMap( ( group ) => group.sort( comparePlanets ) );
    for ( const planet of ordered ) planet.mentions = mentionsIn( planet.sites );
    const graph = buildResultGraph( ordered, [ ...links ].sort( compareLinks ) );
    graph.byVersion = new Map( graph.rows.map( ( row ) => [ resultKey( row.site ), row ] ) );
    graphs.set( rows, graph );
    return graph;
}

export function readPath( graph, hash ) {
    if ( !isPathReader( hash ) ) return;
    const [ address, query, extra ] = hash.split( '?' );
    if ( extra !== undefined || ( query !== undefined && !/^at=[^&]+$/.test( query ) ) ) return;
    let parts, focus;
    try {
        parts = address.split( '/' ).slice( 1 ).map( decodeURIComponent );
        if ( query ) focus = decodeURIComponent( query.slice( 3 ) );
    } catch {
        return;
    }
    if ( ![ 0, 2, 4, 5 ].includes( parts.length ) ) return;
    if ( parts.length === 5 && !/^[1-9]\d*$/.test( parts[ 4 ] ) ) return;
    const endpoint = ( n ) =>
        [ 'theory', 'numerical' ].includes( parts[ n ] ) &&
        graph.byVersion.get( parts[ n ] + '/' + parts[ n + 1 ] );
    const start = parts.length ? endpoint( 0 ) : graph.first;
    const end = parts.length >= 4 ? endpoint( 2 ) : undefined;
    // A missing bookmark must never open an unrelated sample.
    if ( !start || ( parts.length >= 4 && !end ) ) return;
    const path = resultPathFor( graph, start, end, Number( parts[ 4 ] || 1 ) );
    if ( !path || !focus ) return path;
    const stop = path.nodes.indexOf( graph.byVersion.get( focus ) );
    if ( end && stop >= 0 ) return { ...path, stop };
}

export function pathAddress( path ) {
    return pathReaderHref( path.start.site, path.end.site, path.option, path.nodes[ path.stop ]?.site );
}

export function pathFrom( graph, row ) {
    const start = graph.byVersion.get( resultKey( row ) );
    if ( !start ) return;
    return {
        href: pathReaderHref( row ),
        count: graph.reach( start ).size - 1,
        label: start.planet.id + ' ' + start.site.code,
    };
}

export function pathBetween( graph, first, second, option = 1 ) {
    const start = graph.byVersion.get( resultKey( first ) );
    const end = graph.byVersion.get( resultKey( second ) );
    if ( start && end ) return resultPathFor( graph, start, end, option );
}

// A subgraph can drop a shorter path or change the option numbers.
// Recover the same sequence by adding the sizes of the preceding branches,
// using the same canonical direction as resultPathFor.
export function fullPathOption( graph, sites ) {
    const route = sites.map( ( site ) => graph.byVersion.get( resultKey( site ) ) );
    if ( route.length < 2 || route.some( ( row ) => !row ) ) return;
    if ( route[ 0 ].key > route.at( -1 ).key ) route.reverse();
    const seen = graph.reach( route[ 0 ] );
    if ( seen.get( route.at( -1 ).key )?.distance !== route.length - 1 ) return;
    let option = 1;
    for ( let i = route.length - 1; i > 0; i-- ) {
        const parents = seen.get( route[ i ].key )?.parents;
        if ( !parents ) return;
        const position = parents.findIndex( ( step ) => step.from === route[ i - 1 ].key );
        if ( position < 0 ) return;
        for ( const { from } of parents.slice( 0, position ) ) option += seen.get( from ).count;
    }
    return option;
}

// Find a shortest path through each alternative result without enumerating
// all possible paths. Its distances to the two ends must add to the minimum.
export function pathAlternatives( graph, path ) {
    const choices = [];
    if ( path.count === 1 ) return choices;
    const toEnd = graph.reach( path.end );
    for ( const [ key, { distance } ] of graph.reach( path.start ) ) {
        if ( distance + toEnd.get( key ).distance !== path.steps.length ) continue;
        const row = graph.byKey.get( key );
        if ( row === path.nodes[ distance ] ) continue;
        const before = resultPathFor( graph, path.start, row );
        const after = resultPathFor( graph, row, path.end );
        const sequence = before.nodes.concat( after.nodes.slice( 1 ) );
        const option = fullPathOption(
            graph,
            sequence.map( ( node ) => node.site ),
        );
        if ( option ) choices.push( { row, option, stop: distance } );
    }
    return choices.sort( ( a, b ) => a.option - b.option );
}

// A record can list several results on either side. Only cite the two
// versions on this step, retaining the source order of the record.
export function pathSources( { sites, link } ) {
    return sites.flatMap( ( row ) =>
        link.sources
            .filter(
                ( source ) =>
                    source.paperId === row.claim.paperId && source.claimIds?.includes( row.claim.id ),
            )
            .map( ( { url, locator } ) => ( {
                paperId: row.claim.paperId,
                claimId: row.claim.id,
                section: row.section,
                code: row.code,
                url,
                locator,
            } ) ),
    );
}

export function pathSteps( path, base ) {
    const address = ( href ) => new URL( href, base ).href;
    function record( entry ) {
        if ( entry.mention ) {
            const { from, to, number, quotes } = entry.mention;
            return {
                type: 'mention',
                from: resultKey( from ),
                to: resultKey( to ),
                number,
                quotes,
                atlasUrl: address( mentionHref( from, to ) ),
            };
        }
        const { id, type, basis, label, detail } = entry.link;
        return {
            id,
            type,
            basis,
            label,
            detail,
            sources: pathSources( entry ),
            atlasUrl: address( linkHref( id ) ),
        };
    }
    return path.steps.map( ( step ) => ( {
        from: resultKey( step.from.site ),
        to: resultKey( step.to.site ),
        records: step.records.map( record ),
    } ) );
}

export function pathPacket( path, base ) {
    const { start, end, nodes, option, count } = path;
    const address = ( href ) => new URL( href, base ).href;
    return {
        ...researchPacket(
            nodes.map( ( row ) => row.site ),
            base,
        ),
        path: {
            url: address( pathAddress( path ) ),
            galaxyUrl: address(
                galaxyResultHref( 'result-path', start.site, end.site, option, path.stop ),
            ),
            focus: path.nodes[ path.stop ] && resultKey( path.nodes[ path.stop ].site ),
            option,
            count,
            scope: 'Steps give the reading order. A mention retains its original direction. A path cannot establish a proof or transfer a check.',
            steps: pathSteps( path, base ),
        },
    };
}
