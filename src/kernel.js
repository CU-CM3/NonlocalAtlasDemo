export const proofScopes = {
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

export function kernelHref( id = '', name = '' ) {
    const query = new URLSearchParams( { lean: id } );
    if ( name ) query.set( 'declaration', name );
    return './?' + query.toString();
}

export function targetProof( kernel, id ) {
    return Object.hasOwn( kernel?.byClaim || {}, id ) ? kernel.byClaim[ id ] : null;
}

// A claim may have more than one checked declaration. Only an unambiguous
// name match can override the default when searching the claim list.
export function matchDeclaration( proof, query = '' ) {
    if ( !proof ) return '';
    const names = proof.names;
    for ( const token of query.toLowerCase().split( /\s+/ ).filter( Boolean ) ) {
        const exact = names.find( ( name ) => name.toLowerCase() === token );
        if ( exact ) return exact;
        const partial = names.filter( ( name ) => name.toLowerCase().includes( token ) );
        if ( partial.length === 1 ) return partial[ 0 ];
    }
    return names[ 0 ];
}

export function addressMatches( kernel, id, name ) {
    return !id || !name || Boolean( targetProof( kernel, id )?.names.includes( name ) );
}

async function verifiedBytes( url, digest ) {
    const response = await fetch( url, { cache: 'no-cache' } );
    if ( !response.ok ) throw new Error( 'Download failed' );
    const bytes = await response.arrayBuffer();
    const value = await crypto.subtle.digest( 'SHA-256', bytes );
    const actual = Array.from( new Uint8Array( value ), ( b ) => b.toString( 16 ).padStart( 2, '0' ) ).join(
        '',
    );
    if ( actual !== digest ) throw new Error( 'Source checksum mismatch' );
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
        for ( const name of row.names ) {
            const d = declarations.get( name );
            if ( !d || d.kind !== 'theorem' || d.claim !== id ) throw new Error( 'Unknown proof' );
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
    const bytes = await verifiedBytes( './data/NonlocalKernel.zip', kernel.archiveSha256 );
    saveFile(
        bytes,
        'NonlocalKernel-' + kernel.version + '-' + kernel.digest.slice( 0, 8 ) + '.zip',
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
