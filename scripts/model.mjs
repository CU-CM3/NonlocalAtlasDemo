import { readFile } from 'node:fs/promises';
import { paperGroupName } from '../src/paper-groups.js';
import { importanceLevels, importanceScore } from '../src/paper-relations.js';

const publicFields = {
    papers: [
        'id',
        'visibility',
        'title',
        'shortTitle',
        'authors',
        'year',
        'versionYear',
        'doi',
        'url',
        'source',
        'status',
        'summary',
        'role',
        'demoQuestion',
        'readingGuide',
        'journal',
        'tier',
        'cluster',
        'versionLabel',
        'versionUrl',
        'citationCount',
        'citationSource',
        'citationCheckedAt',
        'impactNote',
        'catalogueNotes',
        'theoremIndex',
        'extractionNote',
        'priorities',
        'sourceSha256',
        'tagline',
        'keywords',
    ],
    tasks: [ 'id', 'visibility', 'paperId', 'title', 'goal', 'workflow', 'stage' ],
    claims: [
        'id',
        'visibility',
        'paperId',
        'version',
        'title',
        'statement',
        'assumptions',
        'locator',
        'scope',
        'workflow',
        'verdict',
        'number',
        'notation',
        'importance',
        'sourceUrl',
        'sourceVersion',
        'extractionStatus',
        'reviewNotes',
        'priority',
        'claimKind',
    ],
    reviews: [
        'id',
        'visibility',
        'claimId',
        'reviewer',
        'method',
        'result',
        'scope',
        'notes',
        'evidenceIds',
    ],
    evidence: [
        'id',
        'visibility',
        'claimId',
        'kind',
        'status',
        'scope',
        'summary',
        'url',
        'command',
        'environment',
        'artifactSha256',
        'fidelity',
        'noSorry',
        'axioms',
        'widget',
    ],
    edges: [
        'id',
        'visibility',
        'from',
        'to',
        'kind',
        'source',
        'locator',
        'rationale',
        'evidenceIds',
        'importanceScore',
        'connectionType',
        'connectionDetail',
    ],
    audits: [
        'id',
        'visibility',
        'targetId',
        'targetType',
        'method',
        'reviewer',
        'checkedAt',
        'result',
        'source',
        'locator',
        'notes',
    ],
    relations: [
        'id',
        'visibility',
        'from',
        'to',
        'type',
        'basis',
        'importanceScore',
        'importance',
        'label',
        'detail',
        'importanceReason',
        'edgeIds',
        'sources',
    ],
};
export const collections = Object.keys( publicFields );
const scopeTextFields = [ 'selectionNote', 'relatedNote', 'discoveryNote', 'formalSystem' ];
const discoveryLists = [ 'additionalQueries', 'requiredTitleTerms', 'excludedTitleTerms' ];

function assertValid( condition, message ) {
    if ( !condition ) {
        throw new Error( message );
    }
}

function hasText( value ) {
    return typeof value === 'string' && value.trim().length > 0;
}

function isTextList( value ) {
    return Array.isArray( value ) && value.every( hasText );
}

function expectChoice( value, choices, label ) {
    assertValid( choices.includes( value ), label + ': invalid value' );
}

function validateImportanceScore( row ) {
    const score = row.importanceScore;
    assertValid(
        Number.isInteger( score ) && score >= 1 && score <= importanceLevels.length,
        row.id + ': importanceScore must be an integer from 1 to ' + importanceLevels.length,
    );
}

function expectHttps( value, label ) {
    const url = URL.canParse( value ) ? new URL( value ) : null;
    assertValid(
        url?.protocol === 'https:' && !url.username && !url.password,
        label + ': https URL required',
    );
}

function expectTextFields( row, names ) {
    for ( const name of names ) {
        assertValid( hasText( row[ name ] ), row.id + ': missing ' + name );
    }
}

function validateScope( data ) {
    assertValid( data?.schemaVersion === '0.1', 'unsupported schemaVersion' );
    assertValid( hasText( data.title ), 'missing title' );
    const cutoff = data.scope?.researchYearMax;
    assertValid(
        Number.isInteger( cutoff ) && cutoff >= 1600 && cutoff <= 9999,
        'scope.researchYearMax must be an integer from 1600 to 9999',
    );
    expectChoice( data.scope.topicStatus, [ 'candidate', 'selected' ], 'topicStatus' );
    assertValid( hasText( data.scope.topic ) && hasText( data.scope.note ), 'missing scope description' );
    if ( data.scope.excludedDois !== undefined )
        assertValid( isTextList( data.scope.excludedDois ), 'excludedDois must be strings' );
    for ( const key of scopeTextFields )
        if ( data.scope[ key ] !== undefined )
            assertValid( hasText( data.scope[ key ] ), 'scope.' + key + ' must contain text' );
    if ( data.scope.discovery !== undefined ) {
        const settings = data.scope.discovery;
        assertValid(
            settings && typeof settings === 'object' && !Array.isArray( settings ),
            'scope.discovery must be an object',
        );
        if ( settings.savedSearch !== undefined )
            assertValid(
                typeof settings.savedSearch === 'boolean',
                'scope.discovery.savedSearch must be true or false',
            );
        if ( settings.query !== undefined ) {
            const length = typeof settings.query === 'string' ? settings.query.trim().length : 0;
            assertValid(
                length >= 3 && length <= 200,
                'scope.discovery.query must contain 3 to 200 characters',
            );
        }
        for ( const key of discoveryLists )
            if ( settings[ key ] !== undefined )
                assertValid(
                    isTextList( settings[ key ] ),
                    'scope.discovery.' + key + ' must be an array of nonempty strings',
                );
    }
}

function createLookup( data ) {
    const records = new Map();

    for ( const collection of collections ) {
        assertValid( Array.isArray( data[ collection ] ), collection + ' must be an array' );
        for ( const row of data[ collection ] ) {
            assertValid(
                row && typeof row.id === 'string' && /^[A-Za-z0-9_.@-]+$/.test( row.id ),
                collection + ': invalid id',
            );
            assertValid( !records.has( row.id ), 'duplicate id: ' + row.id );
            expectChoice( row.visibility, [ 'public', 'private' ], row.id + '.visibility' );
            records.set( row.id, { collection, row } );
        }
    }

    return ( id, collection ) => {
        const record = records.get( id );
        assertValid(
            record?.collection === collection,
            'missing ' + collection + ' reference: ' + id,
        );
        return record.row;
    };
}

function validatePaper( paper, cutoff ) {
    expectTextFields( paper, [ 'title', 'shortTitle', 'doi', 'summary' ] );
    assertValid(
        isTextList( paper.authors ) && paper.authors.length > 0,
        paper.id + ': missing authors',
    );
    if ( paper.keywords !== undefined )
        assertValid(
            isTextList( paper.keywords ) && paper.keywords.length >= 2 && paper.keywords.length <= 3,
            paper.id + ': two or three keywords required',
        );
    for ( const key of [ 'year', 'versionYear' ] )
        assertValid(
            Number.isInteger( paper[ key ] ) && paper[ key ] >= 1600 && paper[ key ] <= cutoff,
            paper.id + '.' + key + ' must be an integer from 1600 to ' + cutoff,
        );
    assertValid( /^10\.\d{4,9}\//.test( paper.doi ), paper.id + ': invalid DOI' );
    expectHttps( paper.url, paper.id );
    expectHttps( paper.source, paper.id );
    expectChoice( paper.status, [ 'candidate', 'selected' ], paper.id );
    for ( const key of [ 'role', 'demoQuestion', 'journal' ] )
        if ( paper[ key ] !== undefined )
            assertValid( hasText( paper[ key ] ), paper.id + ': invalid ' + key );
    if ( paper.readingGuide !== undefined )
        assertValid( isTextList( paper.readingGuide ), paper.id + ': readingGuide must be text items' );
    if ( paper.tier !== undefined ) expectChoice( paper.tier, [ 'core', 'secondary' ], paper.id );
    if ( paper.versionUrl !== undefined ) expectHttps( paper.versionUrl, paper.id );
    if ( paper.citationCount !== undefined ) {
        assertValid(
            Number.isInteger( paper.citationCount ) && paper.citationCount >= 0,
            paper.id + ': citation count',
        );
        expectHttps( paper.citationSource, paper.id );
        assertValid(
            Number.isFinite( Date.parse( paper.citationCheckedAt ) ),
            paper.id + ': citation date',
        );
    }
    if ( paper.catalogueNotes !== undefined )
        assertValid( isTextList( paper.catalogueNotes ), paper.id + ': catalogueNotes' );
    for ( const key of [ 'theoremIndex', 'priorities' ] )
        if ( paper[ key ] !== undefined ) assertValid( isTextList( paper[ key ] ), paper.id + ': ' + key );
    if ( paper.sourceSha256 !== undefined )
        assertValid( /^[a-f0-9]{64}$/.test( paper.sourceSha256 ), paper.id + ': source hash' );
}

function validateTask( task, lookup ) {
    lookup( task.paperId, 'papers' );
    expectTextFields( task, [ 'title', 'goal' ] );
    expectChoice( task.workflow, [ 'plan', 'in_progress', 'finished' ], task.id );
    expectChoice(
        task.stage,
        [ 'source', 'extract', 'review', 'evidence', 'decision', 'release' ],
        task.id,
    );
}

function validateClaim( claim, lookup ) {
    lookup( claim.paperId, 'papers' );
    expectTextFields( claim, [ 'title', 'statement', 'locator', 'scope' ] );
    assertValid(
        Number.isInteger( claim.version ) && claim.version > 0,
        claim.id + ': invalid version',
    );
    assertValid(
        isTextList( claim.assumptions ) && claim.assumptions.length > 0,
        claim.id + ': assumptions required',
    );
    expectChoice( claim.workflow, [ 'plan', 'in_progress', 'finished' ], claim.id );
    expectChoice(
        claim.verdict,
        [ 'unreviewed', 'in_review', 'supported', 'conditional', 'refuted', 'unresolved' ],
        claim.id,
    );
    for ( const key of [ 'notation', 'reviewNotes' ] )
        if ( claim[ key ] !== undefined ) assertValid( isTextList( claim[ key ] ), claim.id + ': ' + key );
    if ( claim.sourceUrl !== undefined ) expectHttps( claim.sourceUrl, claim.id );
    if ( claim.extractionStatus !== undefined )
        expectChoice(
            claim.extractionStatus,
            [ 'source_extracted', 'full_text_statement', 'abstract_contribution', 'derived_example' ],
            claim.id,
        );
}

function validateEvidence( evidence, lookup ) {
    lookup( evidence.claimId, 'claims' );
    expectTextFields( evidence, [ 'scope', 'summary' ] );
    if ( evidence.url !== './data/experiment.json' ) expectHttps( evidence.url, evidence.id );
    expectChoice(
        evidence.kind,
        [ 'numerical', 'formal', 'counterexample', 'analytical' ],
        evidence.id,
    );
    expectChoice( evidence.status, [ 'planned', 'passed', 'failed' ], evidence.id );
    if ( evidence.widget !== undefined )
        assertValid(
            evidence.widget === 'interior-midpoint' && evidence.kind === 'numerical',
            evidence.id + '.widget must be interior-midpoint on numerical evidence',
        );
    if ( evidence.status === 'passed' && [ 'numerical', 'formal' ].includes( evidence.kind ) ) {
        expectTextFields( evidence, [ 'environment' ] );
        if ( !evidence.widget || evidence.command !== undefined )
            expectTextFields( evidence, [ 'command' ] );
        assertValid(
            /^[a-f0-9]{64}$/.test( evidence.artifactSha256 ),
            evidence.id + ': artifact hash required',
        );
    }
    if ( evidence.kind === 'formal' && evidence.status === 'passed' ) {
        assertValid(
            evidence.fidelity === 'checked' &&
                evidence.noSorry === true &&
                isTextList( evidence.axioms ),
            evidence.id + ': formal fidelity / noSorry / axioms required',
        );
    }
}

function validateReview( review, lookup ) {
    lookup( review.claimId, 'claims' );
    expectTextFields( review, [ 'reviewer', 'scope', 'notes' ] );
    expectChoice(
        review.method,
        [ 'analytical', 'ai_review', 'experiment', 'formalization' ],
        review.id,
    );
    expectChoice( review.result, [ 'pass', 'fail', 'inconclusive' ], review.id );
    assertValid( Array.isArray( review.evidenceIds ), review.id + ': evidenceIds required' );
    review.evidenceIds.forEach( ( id ) => {
        assertValid(
            lookup( id, 'evidence' ).claimId === review.claimId,
            review.id + ': evidence belongs to another claim version',
        );
    } );
}

function validateVerdict( claim, reviews, passedEvidence ) {
    if ( [ 'supported', 'conditional' ].includes( claim.verdict ) )
        assertValid(
            reviews.some( ( r ) => r.method === 'analytical' && r.result === 'pass' ) ||
                passedEvidence.some( ( e ) => e.kind === 'formal' ),
            claim.id + ': numerical / AI results cannot establish supported verdict',
        );
    if ( claim.verdict === 'refuted' )
        assertValid(
            reviews.some( ( r ) => r.result === 'fail' ) &&
                passedEvidence.some( ( e ) => e.kind === 'counterexample' ),
            claim.id + ': refutation needs review and counterexample',
        );
}

function validateEdge( edge, lookup, useEdges ) {
    expectChoice( edge.kind, [ 'cites', 'uses', 'propagates_issue', 'repairs' ], edge.id );
    if ( edge.importanceScore !== undefined ) validateImportanceScore( edge );
    const kind = edge.kind === 'cites' ? 'papers' : 'claims';
    lookup( edge.from, kind );
    lookup( edge.to, kind );
    assertValid( edge.from !== edge.to, edge.id + ': self edge' );
    expectHttps( edge.source, edge.id );
    expectTextFields( edge, [ 'locator', 'rationale' ] );
    if ( edge.connectionType !== undefined ) {
        expectChoice( edge.connectionType, [ 'citation', 'method' ], edge.id );
        expectTextFields( edge, [ 'connectionDetail' ] );
    }
    assertValid( Array.isArray( edge.evidenceIds ), edge.id + ': evidenceIds required' );
    edge.evidenceIds.forEach( ( id ) => lookup( id, 'evidence' ) );
    if ( edge.kind === 'propagates_issue' ) {
        assertValid(
            useEdges.has( edge.from + '/' + edge.to ),
            edge.id + ': propagation needs actual use',
        );
        assertValid(
            edge.evidenceIds.some( ( id ) => {
                const v = lookup( id, 'evidence' );
                return (
                    v.status === 'passed' &&
                    [ 'counterexample', 'analytical' ].includes( v.kind ) &&
                    v.claimId === edge.from
                );
            } ),
            edge.id + ': propagation needs downstream evidence',
        );
    }
    if ( edge.kind === 'repairs' ) {
        const from = lookup( edge.from, 'claims' ),
            to = lookup( edge.to, 'claims' );
        assertValid(
            from.paperId === to.paperId && from.version > to.version,
            edge.id + ': repair requires newer version of same paper',
        );
    }
}

function validateAudit( audit, lookup ) {
    expectChoice( audit.targetType, [ 'paper', 'edge' ], audit.id );
    lookup( audit.targetId, audit.targetType === 'paper' ? 'papers' : 'edges' );
    expectChoice( audit.method, [ 'primary_bibliography', 'crossref_metadata' ], audit.id );
    expectChoice( audit.result, [ 'matched', 'unresolved' ], audit.id );
    expectTextFields( audit, [ 'reviewer', 'checkedAt', 'locator', 'notes' ] );
    expectHttps( audit.source, audit.id );
    assertValid( Number.isFinite( Date.parse( audit.checkedAt ) ), audit.id + ': invalid date' );
}

function validateRelation( relation, lookup ) {
    lookup( relation.from, 'papers' );
    lookup( relation.to, 'papers' );
    assertValid( relation.from !== relation.to, relation.id + ': self relation' );
    expectChoice( relation.type, [ 'framework', 'problem', 'comparison' ], relation.id );
    expectChoice( relation.basis, [ 'source_explicit', 'curated_comparison' ], relation.id );
    if ( relation.importanceScore !== undefined ) validateImportanceScore( relation );
    else
        expectChoice(
            relation.importance,
            importanceLevels.map( ( level ) => level.key ),
            relation.id,
        );
    expectTextFields( relation, [ 'label', 'detail', 'importanceReason' ] );
    assertValid( Array.isArray( relation.edgeIds ), relation.id + ': edgeIds required' );
    for ( const id of relation.edgeIds ) {
        const edge = lookup( id, 'edges' );
        assertValid(
            edge.kind === 'cites' &&
                [ relation.from, relation.to ].includes( edge.from ) &&
                [ relation.from, relation.to ].includes( edge.to ),
            relation.id + ': relation edge must connect its papers',
        );
    }
    assertValid(
        Array.isArray( relation.sources ) && relation.sources.length > 0,
        relation.id + ': sources required',
    );
    for ( const s of relation.sources ) {
        lookup( s.paperId, 'papers' );
        assertValid(
            [ relation.from, relation.to ].includes( s.paperId ),
            relation.id + ': source must belong to an endpoint',
        );
        expectHttps( s.url, relation.id );
        assertValid( hasText( s.locator ), relation.id + ': source locator required' );
        assertValid( Array.isArray( s.claimIds ), relation.id + ': source claimIds required' );
        for ( const id of s.claimIds ) {
            assertValid(
                lookup( id, 'claims' ).paperId === s.paperId,
                relation.id + ': claim source belongs to another paper',
            );
        }
    }
    if ( relation.basis === 'curated_comparison' )
        for ( const id of [ relation.from, relation.to ] )
            assertValid(
                relation.sources.some( ( s ) => s.paperId === id && s.claimIds.length ),
                relation.id + ': comparison needs result sources for both papers',
            );
    if ( relation.basis === 'source_explicit' )
        assertValid(
            relation.edgeIds.length > 0,
            relation.id + ': explicit relation needs original citation evidence',
        );
    if ( relation.type === 'framework' )
        assertValid(
            relation.basis === 'source_explicit',
            relation.id + ': framework cannot be inferred from matching topics',
        );
}

function groupByClaim( rows ) {
    const groups = new Map();
    for ( const row of rows ) {
        if ( !groups.has( row.claimId ) ) groups.set( row.claimId, [] );
        groups.get( row.claimId ).push( row );
    }
    return groups;
}

export function validate( data ) {
    validateScope( data );
    const missing = collections.filter( ( name ) => name !== 'papers' && !Object.hasOwn( data, name ) );
    if ( missing.length ) {
        data = { ...data };
        for ( const name of missing ) data[ name ] = [];
    }
    const lookup = createLookup( data );
    for ( const paper of data.papers ) validatePaper( paper, data.scope.researchYearMax );
    for ( const task of data.tasks ) validateTask( task, lookup );
    for ( const claim of data.claims ) validateClaim( claim, lookup );
    for ( const evidence of data.evidence ) validateEvidence( evidence, lookup );
    for ( const review of data.reviews ) validateReview( review, lookup );

    const reviews = groupByClaim( data.reviews );
    const passed = groupByClaim( data.evidence.filter( ( record ) => record.status === 'passed' ) );
    for ( const claim of data.claims ) {
        validateVerdict( claim, reviews.get( claim.id ) ?? [], passed.get( claim.id ) ?? [] );
    }

    const uses = new Set(
        data.edges.filter( ( edge ) => edge.kind === 'uses' ).map( ( edge ) => edge.from + '/' + edge.to ),
    );
    for ( const edge of data.edges ) validateEdge( edge, lookup, uses );
    for ( const audit of data.audits ) validateAudit( audit, lookup );
    for ( const relation of data.relations ) validateRelation( relation, lookup );
    return data;
}

function selectFields( row, keys ) {
    const selected = {};
    for ( const key of keys ) {
        if ( Object.hasOwn( row, key ) ) selected[ key ] = row[ key ];
    }
    return selected;
}

function exportRecord( collection, record ) {
    const row = selectFields( record, publicFields[ collection ] );
    if ( collection === 'papers' ) {
        row.tier ??= 'secondary';
        row.cluster = paperGroupName( row );
    }
    if ( collection === 'edges' || collection === 'relations' )
        row.importanceScore = importanceScore( row );
    if ( collection === 'relations' ) {
        row.importance = importanceLevels[ row.importanceScore - 1 ].key;
        row.sources = record.sources.map( ( source ) =>
            selectFields( source, [ 'paperId', 'url', 'locator', 'claimIds' ] ),
        );
    }
    return row;
}

export function publicData( source ) {
    const data = validate( source );
    const result = {
        schemaVersion: data.schemaVersion,
        title: data.title,
        scope: selectFields( data.scope, [
            'researchYearMax',
            'topicStatus',
            'topic',
            'note',
            'excludedDois',
            ...scopeTextFields,
        ] ),
    };
    if ( data.scope.discovery )
        result.scope.discovery = selectFields( data.scope.discovery, [
            'query',
            'savedSearch',
            ...discoveryLists,
        ] );
    for ( const collection of collections ) {
        result[ collection ] = data[ collection ]
            .filter( ( row ) => row.visibility === 'public' )
            .map( ( row ) => exportRecord( collection, row ) );
    }
    // Every published verdict must still have its supporting public evidence.
    return validate( result );
}

export async function readData( location = new URL( '../src/data/atlas.json', import.meta.url ) ) {
    const source = await readFile( location, 'utf8' );
    return validate( JSON.parse( source ) );
}
