export const proofScopes = {
    full: {
        label: 'Full proof',
        note: 'Lean checked the complete statement and assumptions shown for this version. Any Atlas revision is identified separately.',
    },
    step: {
        label: 'Proof step',
        note: 'Lean checked this step under its stated assumptions. The full paper result still requires a separate check.',
    },
    model: {
        label: 'Related model',
        note: 'Lean checked a related model. Its correspondence with the exact paper edition and hypotheses remains open.',
    },
    experiment: {
        label: 'Worked example',
        note: 'Lean checked a property of this example. Extending it to the full boundary problem remains open.',
    },
    counterexample: {
        label: 'Counterexample',
        note: 'Lean checked the counterexample under the stated placement assumptions. Compare the quantifiers before using it for a different formulation.',
    },
};

export function kernelHref( id = '', name = '', trail = [] ) {
    const query = new URLSearchParams( { lean: id } );
    if ( name ) query.set( 'declaration', name );
    for ( const dependency of trail ) query.append( 'via', dependency );
    return './?' + query.toString();
}

// The scope note is already shown as prose. Excerpts start at the declaration
// so the reader can see the actual type immediately, with original line numbers.
// Keep all lines for full-file view and source downloads.
export function visibleExcerpt( catalog, declaration, whole = false ) {
    const source = excerpt( catalog, declaration, whole );
    if ( whole ) return { source, first: 1 };
    const heading = source.match( /^\/--[\s\S]*?-\/[ \t]*\n/ )?.[ 0 ];
    if ( !heading ) return { source, first: declaration.start };
    return {
        source: source.slice( heading.length ),
        first: declaration.start + heading.split( '\n' ).length - 1,
    };
}

export function targetProof( kernel, id ) {
    return Object.hasOwn( kernel?.byClaim || {}, id ) ? kernel.byClaim[ id ] : null;
}

// The result badge stays attached to the version. Each declaration has
// its own label so a supporting calculation cannot inherit full credit.
export function declarationKind( proof, name ) {
    if ( !proof ) return null;
    if ( proof.steps && name ) return proof.steps.includes( name ) ? 'step' : 'model';
    if ( proof.kind !== 'full' ) return proof.kind;
    if ( name && proof.models?.includes( name ) ) return 'model';
    return !name || name === proof.primary ? 'full' : 'step';
}

export function scopeDescription( claim, proof, name ) {
    const kind = declarationKind( proof, name );
    if ( !kind ) return '';
    const revised = claim?.extractionStatus === 'repaired_statement';
    const context = revised ? 'Atlas revision · ' : '';
    if ( kind === 'model' ) return context + proofScopes.model.note;
    if ( proof.kind === 'full' && kind === 'step' )
        return (
            context +
            'Supporting step. Choose the full proof for the complete statement under the listed assumptions.'
        );
    if ( revised )
        return kind === 'full'
            ? 'Atlas revision · Lean verified this revised statement under the conditions shown here. The original version is separate.'
            : 'Atlas revision · This proof step uses the assumptions of the revised statement.';
    return proofScopes[ kind ].note;
}

// Export only portable fields from the public build. This link is independent
// of the review status and of older formal, analytical or numerical evidence.
export function proofRecord( kernel, id ) {
    if ( !kernel ) return;
    const proof = targetProof( kernel, id );
    const scope = proof && proofScopes[ proof.kind ];
    return {
        claimId: id,
        receipt: kernel.digest,
        kind: proof?.kind || null,
        ...( proof?.primary ? { primary: proof.primary } : {} ),
        ...( proof?.models ? { models: [ ...proof.models ] } : {} ),
        label: scope?.label || 'No Lean verification',
        scope: scope?.note || 'No checked Lean declaration is linked to this version.',
        href: kernelHref( id ),
        declarations: ( proof?.names || [] ).map( ( name ) => ( {
            name,
            kind: declarationKind( proof, name ),
            href: kernelHref( id, name ),
        } ) ),
    };
}

// Treat a recognized paper ID as a complete token, even inside a longer query.
export function claimQuery( query, papers ) {
    const ids = new Set();
    const words = [];
    for ( const term of query.trim().toLowerCase().split( /\s+/ ).filter( Boolean ) ) {
        const key = term.toUpperCase();
        if ( papers.has( key ) ) ids.add( key );
        else words.push( term );
    }
    return ( row ) =>
        ( !ids.size || ids.has( row.paper.id ) ) && words.every( ( word ) => row.search.includes( word ) );
}

// A claim may have more than one checked declaration. Only an unambiguous
// name match can override the default when searching the claim list.
export function matchDeclaration( proof, query = '', fallback = true ) {
    if ( !proof ) return '';
    const names = proof.names;
    const full = query
        .trim()
        .split( /\s+/ )
        .find( ( name ) => names.includes( name ) );
    if ( full ) return full;
    for ( const token of query.toLowerCase().split( /\s+/ ).filter( Boolean ) ) {
        const exact = names.find( ( name ) => name.toLowerCase() === token );
        if ( exact ) return exact;
        const partial = names.filter( ( name ) => name.toLowerCase().includes( token ) );
        if ( partial.length === 1 ) return partial[ 0 ];
    }
    return fallback ? names[ 0 ] : '';
}

// Preserve a precise search match when opening the paper or the result matrix.
// Ordinary topic searches retain the reader's previous choice of declaration.
export function resultDeclaration( row, query ) {
    if ( row?.section === 'numerical' ) return '';
    const names = row?.lean?.declarations?.map( ( item ) => item.name );
    if ( !names?.length || !query?.trim() ) return '';
    return matchDeclaration( { names }, query, false );
}

// Lean names are case sensitive even when the free-text filter is not.
export function exactFirst( matches, query ) {
    const name = query.trim();
    const index = matches.findIndex( ( row ) => row.id === name );
    if ( index <= 0 ) return matches;
    return [ matches[ index ], ...matches.slice( 0, index ), ...matches.slice( index + 1 ) ];
}

// Only URL readers translate historical names. Evidence always uses the
// exact current ID and declaration, including every step of a dependency path.
export function canonicalDeclaration( name ) {
    if ( name?.startsWith( 'Applications.' ) )
        return 'NonLocalLib.Application.' + name.slice( 'Applications.'.length );
    if ( name?.startsWith( 'NonlocalKernel.' ) )
        return 'NonLocalLib.Kernel.' + name.slice( 'NonlocalKernel.'.length );
    return name;
}

// A repeated selector can change meaning when a router reorders its query.
export function paperProof( params, section ) {
    if (
        ![ 'theory', 'numerical' ].includes( section ) ||
        params.getAll( 'section' ).length !== 1 ||
        params.get( 'section' ) !== section ||
        params.getAll( 'proof' ).length !== 1
    )
        return null;
    return canonicalDeclaration( params.get( 'proof' ) ) || null;
}

export function addressMatches( kernel, id, name ) {
    return !id || !name || Boolean( targetProof( kernel, id )?.names.includes( name ) );
}

export function followsDependencies( catalog, root, trail ) {
    const seen = new Set( [ root ] );
    for ( const name of trail ) {
        if ( seen.has( name ) || !catalog.declarations.get( root )?.requires.includes( name ) )
            return false;
        seen.add( name );
        root = name;
    }
    return true;
}

// A stale or partial public index must not look like an unverified result.
export function validIndex( data ) {
    const k = data?.kernel;
    if ( k?.schema !== 1 || !k.counts || !k.byClaim || !k.scopes ) return false;
    if (
        ![ k.catalogSha256, k.archiveSha256, k.digest ].every(
            ( s ) => typeof s === 'string' && /^[a-f0-9]{64}$/.test( s ),
        )
    )
        return false;
    if ( ![ k.mathlib, k.leanCommit ].every( ( s ) => typeof s === 'string' && /^[a-f0-9]{40}$/.test( s ) ) )
        return false;
    if (
        typeof k.toolchain !== 'string' ||
        !k.toolchain ||
        !k.version ||
        !Number.isSafeInteger( k.archiveBytes ) ||
        k.archiveBytes <= 0
    )
        return false;
    const claims = new Map( data.claims.map( ( claim ) => [ claim.id, claim.paperId ] ) );
    const full = new Map();
    for ( const e of data.evidence || [] ) {
        if ( e.kind !== 'formal' || e.status !== 'passed' ) continue;
        if (
            e.fidelity !== 'checked' ||
            e.noSorry !== true ||
            !/^[a-f0-9]{64}$/.test( e.artifactSha256 ) ||
            !e.scope?.trim() ||
            !Array.isArray( e.axioms ) ||
            e.axioms.some(
                ( name ) => ![ 'propext', 'Classical.choice', 'Quot.sound' ].includes( name ),
            ) ||
            full.has( e.claimId ) ||
            k.byClaim[ e.claimId ]?.kind !== 'full'
        )
            return false;
        full.set( e.claimId, e );
    }
    const scopes = {};
    const names = new Set();
    const papers = new Set();
    for ( const [ id, proof ] of Object.entries( k.byClaim ) ) {
        if (
            !claims.has( id ) ||
            !Object.hasOwn( proofScopes, proof?.kind ) ||
            !Array.isArray( proof?.names ) ||
            !proof.names.length
        )
            return false;
        if (
            Object.hasOwn( proof, 'steps' ) &&
            ( proof.kind !== 'step' ||
                !Array.isArray( proof.steps ) ||
                !proof.steps.length ||
                proof.steps.length >= proof.names.length ||
                proof.steps.some( ( n, i ) => n !== proof.names[ i ] ) )
        )
            return false;
        if (
            Object.hasOwn( proof, 'models' ) &&
            ( proof.kind !== 'full' ||
                !Array.isArray( proof.models ) ||
                !proof.models.length ||
                proof.models.length >= proof.names.length ||
                proof.models.some(
                    ( n, i ) =>
                        n !== proof.names[ proof.names.length - proof.models.length + i ] ||
                        n === proof.primary,
                ) )
        )
            return false;
        if ( proof.kind === 'full' ) {
            const match = full.get( id );
            if (
                !match ||
                typeof proof.primary !== 'string' ||
                !proof.primary ||
                proof.primary !== proof.names[ 0 ] ||
                match.id !== 'proof-' + id.replace( '@', '-v' ) ||
                !match.summary?.startsWith( 'Lean checked ' + proof.primary + '. ' )
            )
                return false;
        } else if ( Object.hasOwn( proof, 'primary' ) ) return false;
        scopes[ proof.kind ] = ( scopes[ proof.kind ] || 0 ) + 1;
        papers.add( claims.get( id ) );
        for ( const name of proof.names ) {
            if (
                typeof name !== 'string' ||
                !name.startsWith( 'NonLocalLib.Application.' ) ||
                names.has( name )
            )
                return false;
            names.add( name );
        }
    }
    const count = k.counts;
    return (
        Object.keys( proofScopes ).every( ( s ) => ( scopes[ s ] || 0 ) === k.scopes[ s ] ) &&
        [ count.kernelTheorems, count.applicationTheorems, count.usedKernelTheorems ].every(
            ( n ) => Number.isSafeInteger( n ) && n >= 0,
        ) &&
        count.usedKernelTheorems <= count.kernelTheorems &&
        count.mappedTheorems <= count.applicationTheorems &&
        count.targets === Object.keys( k.byClaim ).length &&
        count.mappedTheorems === names.size &&
        count.papers === papers.size
    );
}

// Bind the page to the exact public index before showing a verification badge.
// This detects stale assets and mixed releases. It is not a signature of origin.
export async function matchesDigest( bytes, digest ) {
    if ( !globalThis.crypto?.subtle || !digest ) return false;
    const value = await crypto.subtle.digest( 'SHA-256', bytes );
    const actual = Array.from( new Uint8Array( value ), ( b ) => b.toString( 16 ).padStart( 2, '0' ) ).join(
        '',
    );
    return actual === digest;
}

async function verifiedBytes( url, digest ) {
    const response = await fetch( url, { cache: 'no-cache' } );
    if ( !response.ok ) throw new Error( 'Download failed' );
    const bytes = await response.arrayBuffer();
    if ( !( await matchesDigest( bytes, digest ) ) ) throw new Error( 'Source checksum mismatch' );
    return bytes;
}

export function indexCatalog( kernel, catalog ) {
    if ( catalog.schema !== 1 || kernel.schema !== 1 || catalog.digest !== kernel.digest ) {
        throw new Error( 'The catalog and the Lean receipt cover different versions' );
    }
    const declarations = new Map( catalog.declarations.map( ( d ) => [ d.name, d ] ) );
    const children = new Map();
    let proofs = 0;
    for ( const [ id, row ] of Object.entries( kernel.byClaim ) ) {
        if ( !Object.hasOwn( proofScopes, row.kind ) || !row.names.length )
            throw new Error( 'Missing scope' );
        if ( row.kind === 'full' ? row.primary !== row.names[ 0 ] : Object.hasOwn( row, 'primary' ) )
            throw new Error( 'Proof scope mismatch' );
        for ( const name of row.names ) {
            const d = declarations.get( name );
            if ( !d || d.kind !== 'theorem' || d.claim !== id ) throw new Error( 'Unknown proof' );
            if ( d.scope !== declarationKind( row, name ) ) throw new Error( 'Proof scope mismatch' );
            proofs++;
        }
    }
    if (
        proofs !== kernel.counts.mappedTheorems ||
        declarations.size !== catalog.declarations.length
    )
        throw new Error( 'Incomplete index' );
    const modules = new Map( Object.entries( catalog.modules ) );
    const lines = new Map( Array.from( modules, ( [ name, file ] ) => [ name, file.source.split( '\n' ) ] ) );
    for ( const d of catalog.declarations ) {
        if ( typeof d.signature !== 'string' || !d.signature.trim() )
            throw new Error( 'Missing checked type' );
        const source = lines.get( d.module );
        if (
            !source ||
            d.start < 1 ||
            d.end > source.length ||
            d.start > d.end ||
            ( d.claim &&
                ( !targetProof( kernel, d.claim )?.names.includes( d.name ) ||
                    source[ d.start - 2 ] !== '-- claim: ' + d.claim ) )
        ) {
            throw new Error( 'Invalid proof range' );
        }
        for ( const name of d.requires ) {
            if ( !declarations.has( name ) ) throw new Error( 'Unknown local dependency' );
            if ( !children.has( name ) ) children.set( name, [] );
            children.get( name ).push( d.name );
        }
    }
    return { declarations, modules, lines, children };
}

const cache = new WeakMap();

export function loadCatalog( kernel ) {
    if ( !cache.has( kernel ) ) {
        const pending = verifiedBytes( './data/kernel.json', kernel.catalogSha256 )
            .then( ( bytes ) => indexCatalog( kernel, JSON.parse( new TextDecoder().decode( bytes ) ) ) )
            .catch( ( error ) => {
                cache.delete( kernel );
                throw error;
            } );
        cache.set( kernel, pending );
    }
    return cache.get( kernel );
}

export function excerpt( catalog, declaration, whole = false ) {
    const lines = catalog.lines.get( declaration.module );
    if ( whole ) return lines.join( '\n' );
    return lines.slice( declaration.start - 1, declaration.end ).join( '\n' );
}

export function scopeNote( catalog, declaration ) {
    const text = excerpt( catalog, declaration );
    return (
        text
            .match( /^\/--([\s\S]*?)-\// )?.[ 1 ]
            .trim()
            .replace( /\s+/g, ' ' ) || ''
    );
}

export function saveFile( body, filename, type = 'text/plain;charset=utf-8' ) {
    const url = URL.createObjectURL( new Blob( [ body ], { type } ) );
    const link = document.createElement( 'a' );
    link.href = url;
    link.download = filename;
    link.click();
    setTimeout( () => URL.revokeObjectURL( url ), 1000 );
}

export async function downloadPackage( kernel ) {
    const bytes = await verifiedBytes( './data/NonLocalLib.zip', kernel.archiveSha256 );
    saveFile(
        bytes,
        'NonLocalLib-' + kernel.version + '-' + kernel.digest.slice( 0, 8 ) + '.zip',
        'application/zip',
    );
}

// Text tokens only. Vue escapes every token, even if a comment contains markup.
export function sourceLines( text, offset ) {
    let block = false;
    const pattern =
        /(?:--.*|\/-.*?-\/|\/-.*|"(?:[^"\\]|\\.)*"|\b(?:theorem|lemma|def|abbrev|structure|variable|namespace|open|end|by|let|have|show|intro|rintro|obtain|calc|exact|apply|refine|simp|simpa|rw|constructor|ext|fun|if|then|else|import|public|noncomputable)\b)/gu;
    return text.split( '\n' ).map( ( line, i ) => {
        const tokens = [];
        if ( block ) {
            tokens.push( { type: 'comment', text: line } );
            if ( line.includes( '-/' ) ) block = false;
        } else {
            let cursor = 0;
            for ( const m of line.matchAll( pattern ) ) {
                if ( cursor < m.index ) tokens.push( { text: line.slice( cursor, m.index ) } );
                const part = m[ 0 ];
                const comment = part.startsWith( '--' ) || part.startsWith( '/-' );
                if ( part.startsWith( '/-' ) && !part.includes( '-/' ) ) block = true;
                tokens.push( {
                    type: comment ? 'comment' : part.startsWith( '"' ) ? 'string' : 'keyword',
                    text: part,
                } );
                cursor = m.index + part.length;
            }
            if ( cursor < line.length ) tokens.push( { text: line.slice( cursor ) } );
        }
        return { number: offset + i, tokens };
    } );
}
