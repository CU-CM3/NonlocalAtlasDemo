import { resultRecord } from './research-tools.js';
import { resultKey } from './search-location.js';
import { studyUrl } from './numerical.js';
import {
    fullPathOption,
    pathAddress,
    pathBetween,
    pathSteps,
    readingGraph,
} from './path-reader.js';

function validId( id ) {
    return typeof id === 'string' && /^[A-Za-z0-9_.@-]+$/.test( id );
}

function identity( { claim, section } ) {
    // Older atlases can store the version in a separate field.
    const version = claim.version ?? Number( claim.id.split( '@' ).at( -1 ) );
    return [ claim.paperId, claim.id, section, version ].join( '/' );
}

function checkRecords( values, field, label ) {
    if ( values === undefined ) return;
    if ( !Array.isArray( values ) || values.some( ( item ) => typeof item?.[ field ] !== 'string' ) )
        throw new Error( label + ' must contain a list of records.' );
}

function checkResult( item, position ) {
    const label = 'Result ' + position;
    const claim = item?.claim;
    if ( !validId( claim?.paperId ) || !validId( claim?.id ) )
        throw new Error( label + ' needs a paper ID and a result ID.' );
    if ( item.section !== 'theory' && item.section !== 'numerical' )
        throw new Error( label + ' needs a theory or numerical section.' );
    const version = claim.version;
    if (
        version === undefined
            ? !/@[1-9]\d*$/.test( claim.id )
            : !Number.isSafeInteger( version ) || version < 1
    )
        throw new Error( label + ' needs a positive result version.' );
    checkRecords( item.reviews, 'id', label + ' reviews' );
    checkRecords( item.evidence, 'id', label + ' evidence' );
}

// JSON object order and the omitted undefined fields in a fresh export carry no meaning.
function equal( saved, current ) {
    if ( saved === current ) return true;
    if ( !saved || !current || typeof saved !== 'object' || typeof current !== 'object' )
        return false;
    if ( Array.isArray( saved ) !== Array.isArray( current ) ) return false;
    const keys = Object.keys( saved ).filter( ( key ) => saved[ key ] !== undefined );
    return (
        keys.length === Object.keys( current ).filter( ( key ) => current[ key ] !== undefined ).length &&
        keys.every( ( key ) => Object.hasOwn( current, key ) && equal( saved[ key ], current[ key ] ) )
    );
}

function recordsEqual( saved, current, key ) {
    if ( saved.length !== current.length ) return false;
    const byId = new Map( saved.map( ( item ) => [ item[ key ], item ] ) );
    return current.every( ( item ) => equal( byId.get( item[ key ] ), item ) );
}

function evidenceAtSite( saved, row, base ) {
    const local = new Map(
        row.evidence
            .filter( ( item ) => [ './data/experiment.json', studyUrl ].includes( item.url ) )
            .map( ( item ) => [ item.id, new URL( item.url, base ) ] ),
    );
    return saved.map( ( entry ) => {
        const target = local.get( entry.id );
        if ( !target || typeof entry.url !== 'string' ) return entry;
        try {
            const url = new URL( entry.url, base );
            if (
                [ 'https:', 'http:' ].includes( url.protocol ) &&
                url.pathname === target.pathname &&
                url.search === target.search &&
                url.hash === target.hash
            )
                return { ...entry, url: target.href };
        } catch {
            // An invalid URL differs from the current artifact.
        }
        return entry;
    } );
}

function changedFields( item, paper, row, base ) {
    const current = resultRecord( row, base );
    const fields = new Set();
    function compare( label, saved, now, keys ) {
        if ( keys.some( ( key ) => Object.hasOwn( saved, key ) && !equal( saved[ key ], now[ key ] ) ) )
            fields.add( label );
    }
    compare( 'Atlas confidence', item, current, [ 'confidence' ] );
    compare( 'Lean evidence', item, current, [ 'lean' ] );
    compare( 'Verdict', item.claim, current.claim, [ 'verdict' ] );
    compare( 'Result title', item.claim, current.claim, [ 'title', 'number' ] );
    compare( 'Statement', item.claim, current.claim, [ 'statement' ] );
    compare( 'Assumptions', item.claim, current.claim, [ 'assumptions' ] );
    compare( 'Scope', item.claim, current.claim, [ 'scope' ] );
    compare( 'Notation', item.claim, current.claim, [ 'notation' ] );
    compare( 'Source', item.claim, current.claim, [
        'sourceVersion',
        'sourceUrl',
        'locator',
        'extractionStatus',
    ] );
    compare( 'Reviews', item.claim, current.claim, [ 'reviewNotes' ] );
    if ( item.reviews && !recordsEqual( item.reviews, current.reviews, 'id' ) ) fields.add( 'Reviews' );
    if (
        item.evidence &&
        !recordsEqual( evidenceAtSite( item.evidence, row, base ), current.evidence, 'id' )
    )
        fields.add( 'Evidence' );
    if ( paper ) {
        compare( 'Paper details', paper, row.paper, [
            'doi',
            'title',
            'authors',
            'year',
            'journal',
            'summary',
        ] );
        compare(
            'Source',
            paper,
            {
                version: row.paper.versionLabel || row.paper.versionYear,
                url: row.paper.versionUrl || row.paper.source || row.paper.url,
            },
            [ 'version', 'url' ],
        );
        if ( paper.externalChecks && !recordsEqual( paper.externalChecks, row.external, 'project' ) )
            fields.add( 'External checks' );
    }
    return [ ...fields ];
}

// Rebuild the sequence from matched local versions. Neither the URLs nor
// the option number in a file can select a path in the current Atlas.
function previewPath( savedPath, rows, preview, base ) {
    const steps = savedPath?.steps;
    if ( !Array.isArray( steps ) || !steps.length || preview.missing.length || preview.duplicates )
        return;
    const sites = [ ...preview.additions, ...preview.existing ];
    if ( steps.length !== sites.length - 1 ) return;
    const available = new Map( sites.map( ( site ) => [ resultKey( site ), site ] ) );
    const route = [];
    let key = steps[ 0 ]?.from;
    for ( const step of steps ) {
        if ( !available.has( key ) || step?.from !== key ) return;
        route.push( available.get( key ) );
        available.delete( key );
        key = step.to;
    }
    if ( !available.has( key ) ) return;
    route.push( available.get( key ) );

    const graph = readingGraph( rows );
    const option = fullPathOption( graph, route );
    if ( !option ) return;
    const path = pathBetween( graph, route[ 0 ], route.at( -1 ), option );
    if ( !path ) return;
    if ( savedPath.focus !== undefined ) {
        path.stop = route.findIndex( ( site ) => resultKey( site ) === savedPath.focus );
        if ( path.stop < 0 ) return;
    }
    const changed = pathSteps( path, base ).some( ( { records }, i ) => {
        const saved = steps[ i ].records;
        if ( !Array.isArray( saved ) || records.length !== saved.length ) return true;
        return records.some( ( record, j ) => {
            const item = saved[ j ];
            return (
                !item ||
                typeof item !== 'object' ||
                Array.isArray( item ) ||
                !equal( { ...item, atlasUrl: record.atlasUrl }, record )
            );
        } );
    } );
    return {
        href: pathAddress( path ),
        sequence: route.map( ( row ) => row.paper.id + ' ' + row.code ),
        changed,
    };
}

export function previewPacket( value, rows, saved, base ) {
    if ( !Array.isArray( value?.papers ) || !Array.isArray( value?.results ) )
        throw new Error( 'Choose a research packet or result export with papers and results.' );
    if ( !value.results.length ) throw new Error( 'The file contains no results.' );
    const papers = new Map();
    for ( const paper of value.papers ) {
        if ( !validId( paper?.id ) || papers.has( paper.id ) )
            throw new Error( 'Each paper needs a unique paper ID.' );
        checkRecords( paper.externalChecks, 'project', 'External checks' );
        papers.set( paper.id, paper );
    }

    const catalog = new Map( rows.map( ( row ) => [ identity( row ), row ] ) );
    const selected = new Set( saved.map( identity ) );
    const seen = new Set();
    const preview = { additions: [], existing: [], missing: [], duplicates: 0, changes: [] };
    for ( const [ i, item ] of value.results.entries() ) {
        checkResult( item, i + 1 );
        const key = identity( item );
        if ( seen.has( key ) ) {
            preview.duplicates++;
            continue;
        }
        seen.add( key );
        const row = catalog.get( key );
        const { paperId, id } = item.claim;
        if ( !row ) {
            preview.missing.push( { paperId, id, section: item.section } );
            continue;
        }
        const target = selected.has( key ) ? preview.existing : preview.additions;
        target.push( row );
        const fields = changedFields( item, papers.get( paperId ), row, base );
        if ( fields.length ) preview.changes.push( { row, fields } );
    }
    if ( Object.hasOwn( value, 'path' ) ) {
        preview.path = previewPath( value.path, rows, preview, base ) || null;
    }
    return preview;
}
