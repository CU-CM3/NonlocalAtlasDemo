export const API = 'https://api.crossref.org/works';
// Older snapshots and callers without an atlas scope use this historical cutoff.
const LEGACY_UNTIL = '2021-12-31';
const requestSpacingMs = 1100;
const dateInNewYork = new Intl.DateTimeFormat( 'en-US', {
    timeZone: 'America/New_York',
    year: 'numeric',
    month: '2-digit',
    day: '2-digit',
} );

function newYorkDate( now ) {
    const date = new Date( now );
    if ( !Number.isFinite( date.getTime() ) ) throw new Error( 'Invalid discovery date' );
    const parts = Object.fromEntries(
        dateInNewYork.formatToParts( date ).map( ( { type, value } ) => [ type, value ] ),
    );
    return `${parts.year}-${parts.month}-${parts.day}`;
}

export function discoveryRange( mode = 'pre2022', now = new Date(), researchYearMax ) {
    if ( mode === 'today' ) return { mode, until: newYorkDate( now ) };
    if ( mode === 'pre2022' ) return { mode, until: LEGACY_UNTIL };
    if ( mode === 'scope' ) {
        if ( !Number.isInteger( researchYearMax ) || researchYearMax < 1600 || researchYearMax > 9999 )
            throw new Error( 'Invalid discovery cutoff year' );
        return { mode, until: researchYearMax + '-12-31' };
    }
    throw new Error( 'Invalid discovery date mode' );
}

function validCutoff( until ) {
    return (
        typeof until === 'string' &&
        /^\d{4}-\d{2}-\d{2}$/.test( until ) &&
        Number.isFinite( Date.parse( until ) ) &&
        new Date( until ).toISOString().slice( 0, 10 ) === until
    );
}

function eligibleDate( parts, until ) {
    if (
        !Array.isArray( parts ) ||
        parts.length < 1 ||
        parts.length > 3 ||
        !parts.every( Number.isInteger ) ||
        !validCutoff( until )
    )
        return false;
    const [ year, month, day ] = parts;
    if ( year < 1600 || ( month !== undefined && ( month < 1 || month > 12 ) ) ) return false;
    if ( day !== undefined && ( day < 1 || day > new Date( Date.UTC( year, month, 0 ) ).getUTCDate() ) )
        return false;

    // A record can specify a year, a year and month, or a complete date.
    const cutoff = until.split( '-' ).map( Number );
    const firstDifference = parts.findIndex( ( value, index ) => value !== cutoff[ index ] );
    return firstDifference < 0 || parts[ firstDifference ] < cutoff[ firstDifference ];
}

function publicationDate( work ) {
    const published = work?.published?.[ 'date-parts' ]?.[ 0 ];
    return published?.[ 0 ] != null ? published : work?.issued?.[ 'date-parts' ]?.[ 0 ];
}

export function workYear( work ) {
    return publicationDate( work )?.[ 0 ] ?? null;
}

export function normalizeDoi( value ) {
    const doi = String( value || '' )
        .trim()
        .replace( /^https?:\/\/(?:dx\.)?doi\.org\//i, '' )
        .replace( /^doi:\s*/i, '' );
    try {
        return decodeURIComponent( doi ).toLowerCase();
    } catch {
        return doi.toLowerCase();
    }
}

function authorName( author ) {
    if ( !author ) return '';
    const personal = [ author.given, author.family ].filter(
        ( part ) => typeof part === 'string' && part.trim(),
    );
    return personal.join( ' ' ) || ( typeof author.name === 'string' ? author.name : '' );
}

const metadataUrl = ( doi ) => API + '/' + encodeURIComponent( doi );

export function candidate( work, until = LEGACY_UNTIL ) {
    const doi = normalizeDoi( work?.DOI );
    const title =
        Array.isArray( work?.title ) && typeof work.title[ 0 ] === 'string' ? work.title[ 0 ].trim() : '';
    const parts = publicationDate( work );
    if ( !/^10\.\d{4,9}\/\S+$/.test( doi ) || !title || !eligibleDate( parts, until ) ) return null;
    const count = work[ 'is-referenced-by-count' ];
    return {
        doi,
        title,
        year: parts[ 0 ],
        publicationDateParts: [ ...parts ],
        authors: Array.isArray( work.author ) ? work.author.map( authorName ).filter( Boolean ) : [],
        citationCount: Number.isSafeInteger( count ) && count >= 0 ? count : null,
        source: metadataUrl( doi ),
        url: 'https://doi.org/' + doi.split( '/' ).map( encodeURIComponent ).join( '/' ),
    };
}

export function exactLinks( work, targets ) {
    const byDoi = new Map( targets.map( ( paper ) => [ normalizeDoi( paper.doi ), paper.id ] ) );
    const links = new Map();
    const references = Array.isArray( work.reference ) ? work.reference : [];
    for ( const [ index, reference ] of references.entries() ) {
        if ( typeof reference?.DOI !== 'string' ) continue;
        const doi = normalizeDoi( reference.DOI );
        if ( !byDoi.has( doi ) ) continue;
        const to = byDoi.get( doi );
        if ( links.has( to ) ) continue;
        const key = reference.key ? ' · key ' + reference.key : '';
        links.set( to, {
            to,
            doi,
            locator: `Crossref reference[${index}]${key}`,
            method: 'exact_doi',
        } );
    }
    return [ ...links.values() ];
}

export function rankCandidates( rows ) {
    return [ ...rows ].sort(
        ( a, b ) => ( b.citationCount ?? -1 ) - ( a.citationCount ?? -1 ) || a.doi.localeCompare( b.doi ),
    );
}

function publicFields( record, keys ) {
    return Object.fromEntries(
        keys.filter( ( key ) => Object.hasOwn( record, key ) ).map( ( key ) => [ key, record[ key ] ] ),
    );
}

function checkedUrl( value ) {
    const url = new URL( value );
    if ( url.protocol !== 'https:' || url.username || url.password )
        throw new Error( 'Unsafe discovery URL' );
    return value;
}

export function snapshotRange( run ) {
    if ( !Object.hasOwn( run, 'dateRange' ) ) return discoveryRange();
    const { mode, until } = run.dateRange ?? {};
    if ( mode === 'scope' && validCutoff( until ) && until.endsWith( '-12-31' ) && until >= '1600-12-31' )
        return { mode, until };
    if ( ![ 'today', 'pre2022' ].includes( mode ) ) throw new Error( 'Invalid discovery date range' );
    const range = discoveryRange( mode, run.checkedAt );
    if ( range.until !== until || range.until > newYorkDate( new Date() ) )
        throw new Error( 'Invalid discovery date range' );
    return range;
}

function publicPaper( paper, until ) {
    const parts = Object.hasOwn( paper, 'publicationDateParts' )
        ? paper.publicationDateParts
        : [ paper.year ];
    if (
        !Number.isInteger( paper.year ) ||
        !eligibleDate( parts, until ) ||
        parts[ 0 ] !== paper.year ||
        !/^10\.\d{4,9}\//.test( paper.doi )
    ) {
        throw new Error( 'Invalid discovery paper' );
    }
    const row = publicFields( paper, [
        'doi',
        'title',
        'year',
        'authors',
        'citationCount',
        'source',
        'url',
        'alternateDois',
    ] );
    checkedUrl( row.source );
    checkedUrl( row.url );
    if ( paper.publicationDateParts ) row.publicationDateParts = [ ...parts ];
    if ( paper.links )
        row.links = paper.links.map( ( link ) =>
            publicFields( link, [ 'to', 'doi', 'locator', 'method' ] ),
        );
    return row;
}

function screeningCounts( returned, rejected, kept ) {
    return {
        returned,
        duplicates: rejected.filter( ( row ) => row.category === 'duplicate' ).length,
        excluded: rejected.filter( ( row ) => row.category === 'excluded' ).length,
        kept,
    };
}

export function publicDiscovery( run ) {
    if ( run?.kind !== 'discovery' || !Number.isFinite( Date.parse( run.checkedAt ) ) )
        throw new Error( 'Invalid discovery snapshot' );
    const range = snapshotRange( run );
    const snapshot = publicFields( run, [
        'kind',
        'checkedAt',
        'provider',
        'query',
        'returned',
        'limitations',
    ] );
    if ( run.dateRange ) snapshot.dateRange = range;
    snapshot.source = checkedUrl( run.source );
    snapshot.sources = run.sources.map( checkedUrl );
    for ( const key of [ 'candidates', 'proposedCores', 'secondary' ] ) {
        snapshot[ key ] = run[ key ].map( ( paper ) => publicPaper( paper, range.until ) );
    }
    snapshot.rejected = run.rejected.map( ( row ) => publicFields( row, [ 'doi', 'reason', 'category' ] ) );
    if ( run.counts ) {
        const counts = screeningCounts(
            snapshot.returned,
            snapshot.rejected,
            snapshot.candidates.length,
        );
        if (
            !Object.entries( counts ).every(
                ( [ key, count ] ) =>
                    Number.isSafeInteger( count ) &&
                    count >= 0 &&
                    Object.hasOwn( run.counts, key ) &&
                    count === run.counts[ key ],
            ) ||
            counts.duplicates + counts.excluded !== snapshot.rejected.length ||
            counts.kept + snapshot.rejected.length !== counts.returned
        ) {
            throw new Error( 'Invalid discovery counts' );
        }
        snapshot.counts = counts;
    }
    return snapshot;
}

function wait( ms, signal ) {
    return new Promise( ( resolve, reject ) => {
        signal?.throwIfAborted();
        const timer = setTimeout( () => {
            signal?.removeEventListener( 'abort', abort );
            resolve();
        }, ms );
        function abort() {
            clearTimeout( timer );
            signal.removeEventListener( 'abort', abort );
            reject( signal.reason ?? new DOMException( 'Canceled', 'AbortError' ) );
        }
        signal?.addEventListener( 'abort', abort, { once: true } );
    } );
}

async function crossrefMessage( url, { fetcher, signal } ) {
    const timeout = AbortSignal.timeout( 25000 );
    const active = signal ? AbortSignal.any( [ signal, timeout ] ) : timeout;
    async function request() {
        active.throwIfAborted();
        const response = await fetcher( url, {
            signal: active,
            headers: { Accept: 'application/json' },
        } );
        active.throwIfAborted();
        return response;
    }
    let response = await request();
    if ( response.status === 429 ) {
        const seconds = Number( response.headers.get( 'retry-after' ) );
        if ( seconds > 15 )
            throw new Error( `Crossref rate limit reached. Retry in ${seconds} seconds` );
        await wait( seconds > 0 && Number.isFinite( seconds ) ? seconds * 1000 : 3000, active );
        response = await request();
    }
    if ( !response.ok ) throw new Error( 'Crossref HTTP ' + response.status );
    const data = await response.json();
    active.throwIfAborted();
    if ( data.status !== 'ok' || !data.message )
        throw new Error( 'Unexpected Crossref response format' );
    return data.message;
}

function auditEdges( paper, work, papers, edges, source ) {
    const references = new Map( exactLinks( work, papers ).map( ( link ) => [ link.to, link ] ) );
    return edges
        .filter( ( edge ) => edge.from === paper.id && edge.kind === 'cites' )
        .map( ( edge ) => {
            const reference = references.get( edge.to );
            return {
                id: edge.id,
                from: edge.from,
                to: edge.to,
                result: reference ? 'matched' : 'unresolved',
                locator: reference?.locator || 'No reference DOI matched in the public metadata',
                source,
            };
        } );
}

export async function auditCorpus( {
    papers,
    edges = [],
    scope,
    fetcher = fetch,
    signal,
    onEvent = () => {},
} ) {
    const until = scope
        ? discoveryRange( 'scope', undefined, scope.researchYearMax ).until
        : LEGACY_UNTIL;
    const audit = {
        kind: 'metadata_audit',
        checkedAt: new Date().toISOString(),
        provider: 'Crossref',
        papers: [],
        edges: [],
        errors: [],
    };
    for ( const paper of papers ) {
        signal?.throwIfAborted();
        try {
            const source = metadataUrl( paper.doi );
            const work = await crossrefMessage( source, { fetcher, signal } );
            const doi = normalizeDoi( paper.doi );
            if ( normalizeDoi( work.DOI ) !== doi )
                throw new Error( 'The returned DOI differs from the requested DOI' );
            const eligible = candidate( work, until );
            const referenceCount = work.reference?.length || 0;
            audit.papers.push( {
                id: paper.id,
                doi,
                citationCount: eligible?.citationCount ?? null,
                year: workYear( work ),
                yearEligible: Boolean( eligible ),
                referenceCount,
                source,
            } );
            audit.edges.push( ...auditEdges( paper, work, papers, edges, source ) );
            onEvent( {
                step: 'verify',
                message: `${paper.id} · References in the retrieved record: ${referenceCount}`,
                paperId: paper.id,
            } );
        } catch ( error ) {
            if ( signal?.aborted ) throw error;
            audit.errors.push( { paperId: paper.id, message: error.message } );
            onEvent( { step: 'error', message: `${paper.id} · ${error.message}` } );
        }
        await wait( requestSpacingMs, signal );
    }
    const byId = ( a, b ) => a.id.localeCompare( b.id );
    audit.papers.sort( byId );
    audit.edges.sort( byId );
    return audit;
}

async function searchWorks( queries, until, { fetcher, signal, onEvent } ) {
    const works = [];
    const sources = [];
    for ( const text of queries ) {
        const url = new URL( API );
        url.search = new URLSearchParams( {
            query: text,
            filter: `until-pub-date:${until},type:journal-article`,
            rows: '40',
            select: 'DOI,title,author,published,issued,is-referenced-by-count,reference,container-title',
        } );
        onEvent( { step: 'discover', message: 'Search query: ' + text } );
        const message = await crossrefMessage( url, { fetcher, signal } );
        if ( !Array.isArray( message.items ) )
            throw new Error( 'Crossref returned no list of search results' );
        works.push( ...message.items );
        sources.push( url.href );
        await wait( requestSpacingMs, signal );
    }
    return { works, sources };
}

function normalizeTerm( text ) {
    return text.trim().toLowerCase().replace( /[-‐‑]/g, '' );
}

function scopeReason( title, required, excluded, tokens ) {
    const forbidden = excluded.find( ( term ) => title.includes( term ) );
    if ( forbidden ) return 'The title contains an excluded term: ' + forbidden;
    const missing = required.find( ( term ) => !title.includes( term ) );
    if ( missing ) return 'The title lacks a required term: ' + missing;
    if ( tokens.length && !tokens.some( ( token ) => title.includes( token ) ) )
        return 'Title does not match the search terms. Manual review is needed.';
    return '';
}

function distinctTitles( ranked, rejected ) {
    const byTitle = new Map();
    const candidates = [];
    for ( const row of ranked ) {
        const title = row.title
            .normalize( 'NFC' )
            .toLowerCase()
            .replace( /[^\p{L}\p{N}]/gu, '' );
        const first = byTitle.get( title );
        if ( first ) {
            first.alternateDois ??= [];
            first.alternateDois.push( row.doi );
            rejected.push( {
                doi: row.doi,
                reason: 'Same title with a different DOI. Flagged for version review and counted once.',
                category: 'duplicate',
            } );
        } else {
            if ( title ) byTitle.set( title, row );
            candidates.push( row );
        }
    }
    return candidates;
}

function screenWorks( works, { queries, rules, until, cores, excludedDois } ) {
    const tokens = normalizeTerm( queries.join( ' ' ) ).match( /\p{L}{4,}/gu ) || [];
    const required = ( rules.requiredTitleTerms ?? [] ).map( normalizeTerm );
    const excludedTerms = ( rules.excludedTitleTerms ?? [] ).map( normalizeTerm );
    const excluded = new Set( excludedDois.map( normalizeDoi ) );
    const byDoi = new Map();
    const rejected = [];
    for ( const work of works ) {
        const row = candidate( work, until );
        if ( !row ) {
            rejected.push( {
                doi: work?.DOI || '',
                reason: 'Missing date or bibliographic data, or published after ' + until,
                category: 'excluded',
            } );
            continue;
        }
        const reason =
            scopeReason( normalizeTerm( row.title ), required, excludedTerms, tokens ) ||
            ( excluded.has( row.doi )
                ? 'Excluded from this collection’s automatic recommendations'
                : '' );
        if ( reason ) rejected.push( { doi: row.doi, reason, category: 'excluded' } );
        else if ( byDoi.has( row.doi ) )
            rejected.push( { doi: row.doi, reason: 'Duplicate DOI', category: 'duplicate' } );
        else byDoi.set( row.doi, { ...row, links: exactLinks( work, cores ) } );
    }
    const candidates = distinctTitles( rankCandidates( [ ...byDoi.values() ] ), rejected );
    const proposedCores = candidates
        .filter( ( row ) => !row.alternateDois )
        .slice( 0, 5 )
        .map( ( { links, ...paper } ) => paper );
    const coreDois = new Set( cores.map( ( paper ) => normalizeDoi( paper.doi ) ) );
    const secondary = candidates.filter( ( row ) => !coreDois.has( row.doi ) && row.links.length );
    const counts = screeningCounts( works.length, rejected, candidates.length );
    return { counts, candidates, proposedCores, secondary, rejected };
}

export async function discover( {
    topic,
    scope = {},
    cores = [],
    excludedDois = scope.excludedDois ?? [],
    dateMode = scope.researchYearMax === undefined ? 'pre2022' : 'scope',
    now = new Date(),
    fetcher = fetch,
    signal,
    onEvent = () => {},
} ) {
    const defaultQuery = ( scope.discovery?.query ?? scope.topic ?? '' ).trim();
    const query = String( topic ?? defaultQuery ).trim();
    if ( query.length < 3 || query.length > 200 )
        throw new Error( 'Enter a search topic between 3 and 200 characters long' );
    const checkedAt = new Date( now ).toISOString();
    const dateRange = discoveryRange( dateMode, now, scope.researchYearMax );
    const rules = query.toLowerCase() === defaultQuery.toLowerCase() ? ( scope.discovery ?? {} ) : {};
    const queries = [ ...new Set( [ query, ...( rules.additionalQueries ?? [] ).map( ( q ) => q.trim() ) ] ) ];
    const { works, sources } = await searchWorks( queries, dateRange.until, {
        fetcher,
        signal,
        onEvent,
    } );
    const screened = screenWorks( works, {
        queries,
        rules,
        until: dateRange.until,
        cores,
        excludedDois,
    } );
    const { counts, proposedCores, secondary } = screened;
    onEvent( {
        step: 'screen',
        message: `${counts.returned} records · duplicates: ${counts.duplicates} · excluded: ${counts.excluded} · retained: ${counts.kept}`,
    } );
    onEvent( {
        step: 'rank',
        message:
            'Core candidates suggested by citation counts in this search: ' + proposedCores.length,
    } );
    onEvent( {
        step: 'verify',
        message: secondary.length + ' candidates cite the exact DOI of a core paper',
    } );
    return {
        kind: 'discovery',
        checkedAt,
        dateRange,
        provider: 'Crossref',
        query,
        source: sources[ 0 ],
        sources,
        returned: works.length,
        ...screened,
        limitations: [
            'Rankings cover only the returned candidates. The search samples a subset of the field and its citations.',
            `Citation counts reflect current Crossref coverage. The publication cutoff of ${dateRange.until} applies to papers only.`,
            'An exact DOI match identifies a bibliographic reference. Proof dependencies, assumptions, and validity require separate checks.',
            'Check versions for matching titles, differing DOIs, preprints, and published articles. A citation may exist without a metadata match.',
        ],
    };
}
