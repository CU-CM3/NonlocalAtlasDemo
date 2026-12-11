import { createHash } from 'node:crypto';
import { readFile, rename, writeFile } from 'node:fs/promises';
import { pathToFileURL } from 'node:url';
import { isDeepStrictEqual, parseArgs } from 'node:util';
import { normalizeDoi } from '../src/discovery.js';
import { readCatalog } from './catalog.mjs';
import { publicData, readData } from './model.mjs';

const snapshot = new URL( '../src/data/external-checks.json', import.meta.url );
const sources = new URL( '../src/data/external-sources.json', import.meta.url );
const readJson = async ( file ) => JSON.parse( await readFile( file, 'utf8' ) );
const formalPapers = 'https://google-deepmind.github.io/formal-papers/';
const arxivPattern = /^(?:\d{4}\.\d{4,5}|[a-z.-]+\/\d{7})(?:v\d+)?$/i;

function field( value, name ) {
    if ( typeof value !== 'string' || !value.trim() ) throw new Error( 'Missing ' + name );
    return value.trim();
}

function https( value ) {
    const url = new URL( field( value, 'source URL' ) );
    if ( url.protocol !== 'https:' || url.username || url.password )
        throw new Error( 'Use an HTTPS URL without credentials.' );
    return url.href;
}

function date( value ) {
    if (
        typeof value !== 'string' ||
        !Number.isFinite( Date.parse( value ) ) ||
        !/^\d{4}-\d\d-\d\d$/.test( value ) ||
        new Date( value ).toISOString().slice( 0, 10 ) !== value
    )
        throw new Error( 'Invalid external check date.' );
    return value;
}

function doiKey( value ) {
    const doi = normalizeDoi( field( value, 'DOI' ) );
    if ( !/^10\.\d{4,9}\/\S+$/.test( doi ) ) throw new Error( 'Invalid DOI.' );
    return doi;
}

function arxivKey( id ) {
    if ( !arxivPattern.test( field( id, 'arXiv ID' ) ) ) throw new Error( 'Invalid arXiv ID.' );
    return id.trim().toLowerCase().replace( /v\d+$/i, '' );
}

function identifiers( papers, arxivByDoi ) {
    const byArxiv = new Map();
    const byDoi = new Map();
    const dois = new Set( papers.filter( ( p ) => p.doi ).map( ( p ) => doiKey( p.doi ) ) );
    function associate( doi, id ) {
        const key = arxivKey( id );
        if ( byArxiv.has( key ) && byArxiv.get( key ) !== doi )
            throw new Error( 'Ambiguous arXiv ID ' + key );
        byArxiv.set( key, doi );
        if ( !byDoi.has( doi ) ) byDoi.set( doi, new Set() );
        byDoi.get( doi ).add( key );
    }
    for ( const paper of papers ) {
        if ( !paper.doi ) continue;
        const doi = doiKey( paper.doi );
        for ( const link of [ paper.versionUrl, paper.source, paper.url ] ) {
            const id = link?.match(
                /^https?:\/\/(?:www\.)?arxiv\.org\/(?:abs|pdf)\/([^?#]+?)(?:\.pdf)?(?:[?#]|$)/i,
            )?.[ 1 ];
            if ( id ) associate( doi, id );
        }
    }
    for ( const [ doi, id ] of Object.entries( arxivByDoi ) ) {
        const key = doiKey( doi );
        if ( dois.has( key ) ) associate( key, id );
    }
    return ( { doi, arxiv } ) => {
        const key = doi ? doiKey( doi ) : null;
        const id = arxiv ? arxivKey( arxiv ) : null;
        const mapped = byArxiv.get( id );
        if ( !key && !arxiv ) throw new Error( 'Each check needs a DOI or arXiv ID.' );
        if (
            key &&
            id &&
            ( ( mapped && key !== mapped ) || ( byDoi.has( key ) && !byDoi.get( key ).has( id ) ) )
        )
            throw new Error( 'Conflicting paper identifiers.' );
        return dois.has( key ) ? key : mapped;
    };
}

// Keep paper-level reports outside the versioned Atlas review and evidence collections.
export function projectChecks( projects, papers, arxivByDoi = {} ) {
    const match = identifiers( papers, arxivByDoi );
    const names = new Set();
    return projects.map( ( source ) => {
        const project = field( source.project, 'project name' );
        if ( names.has( project ) ) throw new Error( 'Duplicate project ' + project );
        names.add( project );
        const records = [];
        const seen = new Set();
        for ( const row of source.records ) {
            const doi = match( row );
            const record = {
                doi,
                url: https( row.url ),
                scope: field( row.scope, 'check scope' ),
                version: field( row.version, 'source version' ),
                checkedAt: date( row.checkedAt ),
            };
            if ( row.versionUrl != null ) record.versionUrl = https( row.versionUrl );
            if ( row.notesUrl != null ) record.notesUrl = https( row.notesUrl );
            if ( row.curatorNote != null ) {
                if ( !record.notesUrl ) throw new Error( 'An Atlas note needs a source link.' );
                record.curatorNote = field( row.curatorNote, 'Atlas note' );
            }
            if ( !doi ) continue;
            if ( seen.has( doi ) ) throw new Error( 'Duplicate check for ' + doi + ' in ' + project );
            seen.add( doi );
            records.push( record );
        }
        const result = {
            project,
            url: https( source.url ),
            updatedAt: date( source.updatedAt ),
            records,
        };
        if ( source.manual === true ) result.manual = true;
        return result;
    } );
}

async function download( url ) {
    const response = await fetch( https( url ), {
        signal: AbortSignal.timeout( 45000 ),
        redirect: 'error',
    } );
    if ( response.status !== 200 )
        throw new Error(
            'Cannot read the full response from ' + url + ' (HTTP ' + response.status + ').',
        );
    // An upstream page can be valid JSON and still omit records from the feed.
    if (
        response.headers.has( 'content-range' ) ||
        /;\s*rel\s*=\s*"?\b(?:next|prev|previous)\b/i.test( response.headers.get( 'link' ) )
    )
        throw new Error( 'The response contains a partial list. Check ' + url );
    const body = await response.json();
    const total = response.headers.get( 'x-total-count' );
    if (
        Array.isArray( body ) &&
        total !== null &&
        ( !/^\d+$/.test( total ) || Number( total ) !== body.length )
    )
        throw new Error( 'The record count differs from X-Total-Count at ' + url );
    return body;
}

// The upstream index uses FNV-1a on the UTF-8 slug to locate a released paper.
async function formalDetails( row, manifest, get, curatorNotes ) {
    const count = manifest.buckets.abs;
    if ( !Number.isSafeInteger( count ) || count < 1 )
        throw new Error( 'Missing Formal Papers detail index.' );
    let hash = 2166136261;
    for ( const byte of Buffer.from( row.slug ) ) hash = Math.imul( hash ^ byte, 16777619 ) >>> 0;
    const detail = ( await get( formalPapers + 'data/abs/a_' + ( hash % count ) + '.json' ) )[ row.slug ];
    const paper = detail?.paper;
    if (
        paper?.slug !== row.slug ||
        paper.arxiv_id !== row.arxiv_id ||
        paper.is_disproof !== row.is_disproof ||
        paper.megatheorem_count !== row.megatheorem_count ||
        !/^formal-papers-[a-z0-9-]+$/.test( paper.repo_name )
    )
        throw new Error( 'Invalid release record for ' + row.slug );
    const path = field( paper.repo_subdir, 'release directory' ).replace( /\/$/, '' ).split( '/' );
    if ( path.some( ( part ) => !part || part === '.' || part === '..' ) )
        throw new Error( 'Invalid release directory.' );
    const markdown = field( detail.readme?.raw_markdown, 'formalization notes' );
    const extra = {};
    let revision = 'main';
    const edition = markdown.match(
        /^> This formalization is of (v[1-9]\d*) of the paper on arXiv\b/m,
    )?.[ 1 ];
    if ( edition && arxivPattern.test( row.arxiv_id ) ) {
        const id = arxivKey( row.arxiv_id ) + edition;
        extra.version = 'arXiv ' + id;
        extra.versionUrl = 'https://arxiv.org/abs/' + id;
    }
    const note = curatorNotes[ row.slug ];
    if ( note ) {
        if ( !/^[0-9a-f]{64}$/.test( note.readmeSha256 ) || !/^[0-9a-f]{40}$/.test( note.commit ) )
            throw new Error( 'Invalid README hash or source commit for ' + row.slug );
        const digest = createHash( 'sha256' ).update( markdown ).digest( 'hex' );
        if ( digest === note.readmeSha256 ) {
            revision = note.commit;
            extra.curatorNote = field( note.text, 'Atlas note' );
        } else
            console.log(
                'The Atlas summary no longer matches ' +
                    row.slug +
                    '. Review the new notes before restoring it.\n  README SHA-256 ' +
                    digest,
            );
    }
    extra.notesUrl =
        `https://github.com/google-deepmind/${paper.repo_name}/blob/${revision}/` +
        path.map( encodeURIComponent ).join( '/' ) +
        '/README.md#formalization-notes';
    return extra;
}

export async function formalCatalog( get = download, match = () => false, curatorNotes = {} ) {
    const base = formalPapers + 'data/';
    const manifestUrl = base + 'manifest.json';
    const manifest = await get( manifestUrl );
    const count = manifest.buckets?.catalog_shards;
    if (
        manifest.version !== 1 ||
        manifest.released_only !== true ||
        !Number.isSafeInteger( count ) ||
        count < 1 ||
        count > 1024
    )
        throw new Error( 'Invalid Formal Papers manifest.' );
    const checkedAt = date( manifest.built_at.slice( 0, 10 ) );
    const seen = new Set();
    const records = [];
    for ( let i = 0; i < count; i++ ) {
        const rows = await get( base + 'catalog/c_' + i + '.json' );
        if ( !Array.isArray( rows ) || !rows.length ) throw new Error( 'Invalid catalog partition ' + i );
        for ( const row of rows ) {
            const slug = field( row.slug, 'Formal Papers slug' );
            if ( seen.has( slug ) ) throw new Error( 'Duplicate Formal Papers entry ' + slug );
            seen.add( slug );
            // Some non-arXiv works use an internal slug in the arxiv_id field.
            const arxiv = field( row.arxiv_id, 'catalog ID' );
            if ( slug.startsWith( 'arxiv-' ) && !arxivPattern.test( arxiv ) )
                throw new Error( 'Invalid arXiv ID for ' + slug );
            const slugId = slug.match( /^arxiv-(\d{4}\.\d{4,5})$/ )?.[ 1 ];
            if ( slugId && slugId !== arxivKey( arxiv ) )
                throw new Error( 'Conflicting arXiv ID for ' + slug );
            if ( !arxivPattern.test( arxiv ) && !row.doi ) continue;
            if (
                ![ 0, 1 ].includes( row.is_disproof ) ||
                !Number.isSafeInteger( row.megatheorem_count ) ||
                row.megatheorem_count < 0
            )
                throw new Error( 'Invalid Formal Papers status for ' + slug );
            const scope = [
                'Lean 4 checks the formal proofs. Compare the definitions and assumptions with the paper.',
            ];
            if ( row.is_disproof )
                scope.push(
                    'The catalog flags a disproof. It can concern an intermediate step. Check the formalization notes for its scope.',
                );
            if ( row.megatheorem_count > 0 ) scope.push( 'The project lists unproved dependencies.' );
            const record = {
                title: row.title,
                doi: row.doi,
                arxiv: arxivPattern.test( arxiv ) ? arxiv : undefined,
                url: formalPapers + '#/abs/' + encodeURIComponent( slug ),
                version: arxivPattern.test( arxiv )
                    ? 'arXiv ' + arxiv + ' · Edition unspecified'
                    : slug,
                checkedAt,
                scope: scope.join( ' ' ),
            };
            if ( match( record ) )
                Object.assign( record, await formalDetails( row, manifest, get, curatorNotes ) );
            records.push( record );
        }
    }
    if ( seen.size !== manifest.paper_count ) throw new Error( 'Incomplete Formal Papers catalog.' );
    if ( !isDeepStrictEqual( manifest, await get( manifestUrl ) ) )
        throw new Error( 'The Formal Papers manifest changed during the import. Retry the update.' );
    console.log( 'Read ' + seen.size + ' entries from Formal Papers.' );
    return records;
}

export async function readExternalChecks( papers ) {
    return projectChecks( await readJson( snapshot ), papers );
}

// A title match is a lead for a curator. It cannot establish identity.
function reportCandidates( records, papers, match ) {
    const key = ( title ) => title.toLowerCase().replace( /[^\p{L}\p{N}]/gu, '' );
    const titles = new Map( papers.filter( ( p ) => p.title ).map( ( p ) => [ key( p.title ), p.doi ] ) );
    for ( const row of records ) {
        if ( !row.title || match( row ) ) continue;
        const doi = titles.get( key( row.title ) );
        if ( doi )
            console.log( 'Check the title match for DOI ' + doi + ' and arXiv ' + row.arxiv + '.' );
    }
}

function reportChanges( previous, result, sources ) {
    const index = ( projects ) =>
        new Map(
            projects.map( ( { project, records } ) => [
                project,
                new Map( records.map( ( row ) => [ row.doi, row ] ) ),
            ] ),
        );
    const before = index( previous );
    const after = index( result );
    const show = ( value ) => ( value == null ? '(absent)' : JSON.stringify( value ) );
    for ( const project of [ ...new Set( [ ...before.keys(), ...after.keys() ] ) ].sort() ) {
        const old = before.get( project ) ?? new Map();
        const next = after.get( project ) ?? new Map();
        const fields = {
            scope: 'Scope',
            version: 'Edition',
            url: 'Report link',
            versionUrl: 'Edition link',
            notesUrl: 'Notes link',
            curatorNote: 'Atlas summary',
        };
        // Formal Papers supplies a catalog build date instead of a review date.
        if ( sources.find( ( source ) => source.project.trim() === project )?.format !== 'formal-papers' )
            fields.checkedAt = 'Source date';
        const changes = [];
        for ( const doi of [ ...new Set( [ ...old.keys(), ...next.keys() ] ) ].sort() ) {
            const prior = old.get( doi );
            const current = next.get( doi );
            if ( !prior ) changes.push( 'Added ' + doi );
            else if ( !current ) changes.push( 'Removed ' + doi );
            else {
                const details = [];
                for ( const [ key, label ] of Object.entries( fields ) ) {
                    if ( prior[ key ] !== current[ key ] )
                        details.push( label + ' · ' + show( prior[ key ] ) + ' → ' + show( current[ key ] ) );
                }
                if ( details.length )
                    changes.push( 'Changed ' + doi + '\n    ' + details.join( '\n    ' ) );
            }
        }
        console.log( project + '\n  ' + ( changes.join( '\n  ' ) || 'No changes.' ) );
    }
}

export async function refresh(
    config,
    papers,
    { get = download, file = snapshot, dryRun = false } = {},
) {
    const projects = [];
    for ( const source of config.projects ) {
        let records;
        if ( source.format === 'formal-papers' ) {
            const match = identifiers( papers, config.arxivByDoi ?? {} );
            records = await formalCatalog( get, match, source.curatorNotes );
            reportCandidates( records, papers, match );
        } else if ( source.feed ) {
            records = await get( https( source.feed ) );
            if ( Array.isArray( records ) )
                records = records.map( ( { curatorNote, ...record } ) => record );
        } else records = source.records;
        if ( !Array.isArray( records ) ) throw new Error( 'Expected a list of external checks.' );
        projects.push( {
            ...source,
            records,
            manual: source.format !== 'formal-papers' && !source.feed,
            updatedAt: new Date().toISOString().slice( 0, 10 ),
        } );
    }
    const result = projectChecks( projects, papers, config.arxivByDoi );
    const previous = await readJson( file ).catch( ( error ) => {
        if ( error.code === 'ENOENT' ) return [];
        throw error;
    } );
    reportChanges( previous, result, config.projects );
    if ( dryRun ) {
        console.log( 'Dry run complete. The snapshot did not change.' );
        return result;
    }
    const temporary = new URL( file.href + '.' + process.pid + '.tmp' );
    await writeFile( temporary, JSON.stringify( result, null, 2 ) + '\n', { flag: 'wx' } );
    await rename( temporary, file );
    return result;
}

if ( process.argv[ 1 ] && import.meta.url === pathToFileURL( process.argv[ 1 ] ).href ) {
    const { values } = parseArgs( { options: { 'dry-run': { type: 'boolean' } } } );
    const atlas = publicData( await readData() );
    const catalog = await readCatalog( atlas );
    const result = await refresh( await readJson( sources ), [ ...atlas.papers, ...catalog.papers ], {
        dryRun: values[ 'dry-run' ],
    } );
    for ( const { project, records } of result )
        console.log(
            project +
                ' matched ' +
                records.length +
                ( records.length === 1 ? ' paper.' : ' papers.' ),
        );
}
