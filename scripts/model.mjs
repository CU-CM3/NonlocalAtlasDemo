import { readFile } from 'node:fs/promises';
import { isStudyRecord, recordedStudy, studyUrl } from '../src/numerical.js';
import { paperGroupName } from '../src/paper-groups.js';
import { importanceLevels, importanceScore } from '../src/paper-relations.js';

const publicFields = {
    papers: [
        'id',
        'visibility',
        'title',
        'shortTitle',
        'mapLabel',
        'authors',
        'year',
        'versionYear',
        'doi',
        'url',
        'source',
        'status',
        'summary',
        'conclusion',
        'role',
        'demoQuestion',
        'readingGuide',
        'journal',
        'tier',
        'cluster',
        'versionLabel',
        'versionUrl',
        'referenceCount',
        'referenceSource',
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
        'section',
        'claimKind',
        'numericalTitle',
    ],
    reviews: [
        'id',
        'visibility',
        'claimId',
        'reviewer',
        'method',
        'purpose',
        'expert',
        'result',
        'scope',
        'notes',
        'independentResult',
        'calculation',
        'sourceUrl',
        'evidenceIds',
    ],
    corrections: [
        'id',
        'visibility',
        'reviewId',
        'statement',
        'assumptions',
        'reasoning',
        'locator',
        'check',
        'result',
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
    groupNotes: [ 'id', 'visibility', 'title', 'summary', 'edgeIds' ],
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
    const url = hasText( value ) && URL.canParse( value ) ? new URL( value ) : null;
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
    assertValid( [ '0.1', '0.2' ].includes( data?.schemaVersion ), 'unsupported schemaVersion' );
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
    if ( data.scope.catalogSource !== undefined )
        expectChoice( data.scope.catalogSource, [ 'NonlocalAtlas' ], 'catalogSource' );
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
    for ( const key of [ 'role', 'demoQuestion', 'journal', 'mapLabel', 'conclusion' ] )
        if ( paper[ key ] !== undefined )
            assertValid( hasText( paper[ key ] ), paper.id + ': invalid ' + key );
    if ( paper.readingGuide !== undefined )
        assertValid( isTextList( paper.readingGuide ), paper.id + ': readingGuide must be text items' );
    if ( paper.tier !== undefined ) expectChoice( paper.tier, [ 'core', 'secondary' ], paper.id );
    if ( paper.versionUrl !== undefined ) expectHttps( paper.versionUrl, paper.id );
    if ( paper.referenceCount !== undefined )
        assertValid(
            Number.isSafeInteger( paper.referenceCount ) && paper.referenceCount >= 0,
            paper.id + ': reference count',
        );
    if ( paper.referenceSource !== undefined ) expectHttps( paper.referenceSource, paper.id );
    if ( paper.citationSource !== undefined || paper.citationCount !== undefined )
        expectHttps( paper.citationSource, paper.id );
    if ( paper.citationCount !== undefined ) {
        assertValid(
            Number.isInteger( paper.citationCount ) && paper.citationCount >= 0,
            paper.id + ': citation count',
        );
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

function validateClaim( claim, lookup, schemaVersion ) {
    lookup( claim.paperId, 'papers' );
    expectTextFields( claim, [ 'title', 'statement', 'locator', 'scope' ] );
    if ( schemaVersion === '0.2' || claim.section !== undefined )
        expectChoice( claim.section, [ 'theory', 'numerical' ], claim.id + '.section' );
    if ( schemaVersion === '0.2' ) {
        assertValid(
            claim.claimKind !== 'mixed' && claim.numericalTitle === undefined,
            claim.id + ': use a separate record for each contribution',
        );
        if (
            [ 'demo', 'numerical' ].includes( claim.claimKind ) ||
            claim.extractionStatus === 'derived_example'
        )
            assertValid( claim.section === 'numerical', claim.id + ': expected a numerical result' );
        if ( claim.extractionStatus ) expectTextFields( claim, [ 'sourceUrl', 'sourceVersion' ] );
        if ( claim.id.includes( '@' ) )
            assertValid( claim.id.endsWith( '@' + claim.version ), claim.id + ': version mismatch' );
    } else if ( claim.claimKind === 'mixed' || claim.numericalTitle !== undefined )
        expectTextFields( claim, [ 'numericalTitle' ] );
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
            [
                'source_extracted',
                'full_text_statement',
                'repaired_statement',
                'source_excerpt',
                'abstract_contribution',
                'derived_example',
            ],
            claim.id,
        );
    if ( claim.extractionStatus === 'repaired_statement' ) {
        assertValid(
            claim.version > 1 &&
                claim.id.endsWith( '@' + claim.version ) &&
                claim.reviewNotes?.some( ( note ) => note.trim() ),
            claim.id + ': an Atlas revision needs a new version and a description of the change',
        );
        expectTextFields( claim, [ 'sourceVersion', 'sourceUrl' ] );
    }
}

function validateEvidence( evidence, lookup ) {
    lookup( evidence.claimId, 'claims' );
    expectTextFields( evidence, [ 'scope', 'summary' ] );
    if ( ![ './data/experiment.json', studyUrl ].includes( evidence.url ) )
        expectHttps( evidence.url, evidence.id );
    if ( isStudyRecord( evidence ) )
        assertValid(
            recordedStudy( evidence ) && lookup( evidence.claimId, 'claims' ).section === 'numerical',
            evidence.id + ': mismatched study or release scope',
        );
    expectChoice(
        evidence.kind,
        [ 'numerical', 'formal', 'counterexample', 'analytical' ],
        evidence.id,
    );
    expectChoice( evidence.status, [ 'planned', 'passed', 'failed' ], evidence.id );
    if ( evidence.widget !== undefined )
        assertValid(
            ( evidence.widget === 'interior-midpoint' &&
                evidence.kind === 'numerical' &&
                evidence.claimId === 'N3-interior-demo@1' &&
                evidence.url === './data/experiment.json' ) ||
                recordedStudy( evidence ),
            evidence.id + ': unsupported numerical widget',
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
        assertValid(
            !evidence.axioms.some( ( name ) => /\bsorryAx\b/.test( name ) ),
            evidence.id + ': passed formal evidence cannot depend on sorryAx',
        );
    }
}

function validateReview( review, lookup ) {
    lookup( review.claimId, 'claims' );
    expectTextFields( review, [ 'reviewer', 'scope', 'notes' ] );
    if ( review.sourceUrl !== undefined ) expectHttps( review.sourceUrl, review.id );
    if ( review.calculation !== undefined )
        assertValid(
            isTextList( review.calculation ) && review.calculation.length > 0,
            review.id + ': calculation needs at least one nonempty paragraph',
        );
    if ( review.independentResult !== undefined )
        assertValid(
            hasText( review.independentResult ) && review.calculation?.length,
            review.id + ': independent result needs a statement and a supporting calculation',
        );
    expectChoice(
        review.method,
        [ 'analytical', 'ai_review', 'experiment', 'formalization' ],
        review.id,
    );
    expectChoice( review.result, [ 'pass', 'fail', 'inconclusive' ], review.id );
    if ( review.purpose !== undefined )
        assertValid(
            review.method === 'ai_review' && review.purpose === 'correctness',
            review.id + ': only AI reviews can specify a correctness assessment',
        );
    if ( review.expert !== undefined )
        assertValid(
            typeof review.expert === 'boolean' && review.method === 'analytical',
            review.id + ': only analytical reviews can specify human expert status',
        );
    assertValid( Array.isArray( review.evidenceIds ), review.id + ': evidenceIds required' );
    review.evidenceIds.forEach( ( id ) => {
        assertValid(
            lookup( id, 'evidence' ).claimId === review.claimId,
            review.id + ': evidence belongs to another claim version',
        );
    } );
}

function validateCorrections( corrections, lookup ) {
    const published = new Set();
    for ( const fix of corrections ) {
        const review = lookup( fix.reviewId, 'reviews' );
        assertValid(
            review.purpose === 'correctness' && review.result !== 'pass',
            fix.id + ': correction needs a concern or inconclusive assessment',
        );
        expectTextFields( fix, [ 'statement', 'reasoning', 'locator', 'check' ] );
        assertValid( isTextList( fix.assumptions ), fix.id + ': invalid correction assumptions' );
        expectChoice( fix.result, [ 'pass', 'fail', 'inconclusive' ], fix.id );
        if ( fix.visibility === 'public' ) {
            assertValid( !published.has( review.id ), fix.id + ': duplicate public correction' );
            published.add( review.id );
        }
    }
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
            reviews.some(
                ( r ) =>
                    r.result === 'fail' &&
                    passedEvidence.some(
                        ( e ) => e.kind === 'counterexample' && r.evidenceIds.includes( e.id ),
                    ),
            ),
            claim.id + ': refutation needs a failing review citing a passed counterexample',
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
    }
    if ( edge.connectionType !== undefined || edge.connectionDetail !== undefined )
        expectTextFields( edge, [ 'connectionDetail' ] );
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
        if ( relation.type === 'framework' )
            assertValid(
                edge.from === relation.from && edge.to === relation.to,
                relation.id + ': framework citation must have the same direction',
            );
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

function validateGroupNote( note, lookup ) {
    expectTextFields( note, [ 'title', 'summary' ] );
    assertValid(
        isTextList( note.edgeIds ) &&
            note.edgeIds.length > 0 &&
            new Set( note.edgeIds ).size === note.edgeIds.length,
        note.id + ': list distinct supporting citations',
    );
    let groups;
    for ( const id of note.edgeIds ) {
        const edge = lookup( id, 'edges' );
        assertValid( edge.kind === 'cites', note.id + ': expected a citation' );
        const from = paperGroupName( lookup( edge.from, 'papers' ) );
        const to = paperGroupName( lookup( edge.to, 'papers' ) );
        groups ??= new Set( [ from, to ] );
        assertValid(
            from !== to && groups.has( from ) && groups.has( to ),
            note.id + ': citations must connect the same two groups',
        );
    }
    return JSON.stringify( [ ...groups ].sort() );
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
    const { originalPaperIds, minimumCitationNeighbors } = data.scope;
    if ( originalPaperIds !== undefined || minimumCitationNeighbors !== undefined ) {
        assertValid(
            isTextList( originalPaperIds ) &&
                originalPaperIds.length > 0 &&
                new Set( originalPaperIds ).size === originalPaperIds.length,
            'List distinct originalPaperIds',
        );
        for ( const id of originalPaperIds ) lookup( id, 'papers' );
        assertValid(
            Number.isInteger( minimumCitationNeighbors ) && minimumCitationNeighbors > 0,
            'minimumCitationNeighbors must be a positive integer',
        );
    }
    for ( const paper of data.papers ) validatePaper( paper, data.scope.researchYearMax );
    for ( const task of data.tasks ) validateTask( task, lookup );
    for ( const claim of data.claims ) validateClaim( claim, lookup, data.schemaVersion );
    for ( const evidence of data.evidence ) validateEvidence( evidence, lookup );
    for ( const review of data.reviews ) validateReview( review, lookup );
    validateCorrections( data.corrections, lookup );

    const reviews = groupByClaim( data.reviews );
    const passed = groupByClaim( data.evidence.filter( ( record ) => record.status === 'passed' ) );
    for ( const claim of data.claims ) {
        validateVerdict( claim, reviews.get( claim.id ) ?? [], passed.get( claim.id ) ?? [] );
    }

    const uses = new Set(
        data.edges.filter( ( edge ) => edge.kind === 'uses' ).map( ( edge ) => edge.from + '/' + edge.to ),
    );
    const references = new Map();
    for ( const edge of data.edges ) {
        validateEdge( edge, lookup, uses );
        if ( edge.kind !== 'cites' || edge.visibility !== 'public' ) continue;
        if ( !references.has( edge.from ) ) references.set( edge.from, new Set() );
        const cited = references.get( edge.from );
        assertValid( !cited.has( edge.to ), edge.id + ': duplicate citation' );
        cited.add( edge.to );
    }
    for ( const [ id, cited ] of references ) {
        const paper = lookup( id, 'papers' );
        // Crossref can omit entries. Only a counted bibliography gives a hard upper bound.
        if ( paper.referenceSource && paper.referenceCount !== undefined )
            assertValid(
                cited.size <= paper.referenceCount,
                id + ': citations exceed bibliography total',
            );
    }
    for ( const audit of data.audits ) validateAudit( audit, lookup );
    for ( const relation of data.relations ) validateRelation( relation, lookup );
    const groupPairs = new Set();
    for ( const note of data.groupNotes ) {
        const pair = validateGroupNote( note, lookup );
        if ( note.visibility !== 'public' ) continue;
        assertValid( !groupPairs.has( pair ), note.id + ': duplicate group note' );
        groupPairs.add( pair );
    }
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

// A repair can keep an existing place in the index only if the archive
// contains a full-text extraction for that exact numbered theorem and edition.
function indexedRepairs( data, withheld ) {
    const byId = new Map( data.claims.map( ( c ) => [ c.id, c ] ) );
    const replacements = new Set();
    for ( const edge of data.edges ) {
        if ( edge.kind !== 'repairs' || !withheld.has( edge.to ) ) continue;
        const current = byId.get( edge.from );
        const original = byId.get( edge.to );
        if (
            current?.extractionStatus !== 'repaired_statement' ||
            original?.extractionStatus !== 'full_text_statement' ||
            original.section !== 'theory' ||
            original.claimKind !== 'theorem' ||
            current.version <= original.version ||
            current.paperId !== original.paperId ||
            current.number !== original.number ||
            current.sourceUrl !== original.sourceUrl ||
            current.sourceVersion !== original.sourceVersion ||
            !current.reviewNotes?.length ||
            !edge.rationale?.trim()
        )
            continue;
        replacements.add( current.id );
    }
    return replacements;
}

function hasTheoremIndex( paper, claims, replacements ) {
    if (
        paper.status !== 'selected' ||
        !paper.theoremIndex?.length ||
        !paper.versionUrl ||
        !paper.versionLabel
    )
        return false;
    const extracted = new Set(
        claims
            .filter(
                ( claim ) =>
                    claim.paperId === paper.id &&
                    claim.section === 'theory' &&
                    claim.claimKind === 'theorem' &&
                    ( claim.extractionStatus === 'full_text_statement' ||
                        replacements.has( claim.id ) ) &&
                    claim.sourceUrl === paper.versionUrl &&
                    claim.sourceVersion === paper.versionLabel,
            )
            .map( ( claim ) => claim.number ),
    );
    return paper.theoremIndex.every( ( label ) => extracted.has( label ) );
}

// Only count distinct neighbors with a checked bibliography, in either direction.
function selectConnectedPapers( data, replacements ) {
    const retained = new Set( data.scope.originalPaperIds );
    for ( const paper of data.papers )
        if ( hasTheoremIndex( paper, data.claims, replacements ) ) retained.add( paper.id );
    const minimum = data.scope.minimumCitationNeighbors;
    const neighbors = new Map( data.papers.map( ( paper ) => [ paper.id, new Set() ] ) );
    const checked = new Set(
        data.audits
            .filter( ( a ) => a.method === 'primary_bibliography' && a.result === 'matched' )
            .map( ( a ) => a.targetId ),
    );
    for ( const edge of data.edges ) {
        if ( edge.kind !== 'cites' || !checked.has( edge.id ) ) continue;
        neighbors.get( edge.from ).add( edge.to );
        neighbors.get( edge.to ).add( edge.from );
    }
    // Recheck papers that lose a neighbor when another candidate drops out.
    const pending = [ ...neighbors.keys() ];
    for ( const id of pending ) {
        const peers = neighbors.get( id );
        if ( !peers || retained.has( id ) || peers.size >= minimum ) continue;
        neighbors.delete( id );
        for ( const peer of peers ) {
            const adjacent = neighbors.get( peer );
            adjacent.delete( id );
            if ( adjacent.size === minimum - 1 ) pending.push( peer );
        }
    }

    restrictRecords( data, neighbors );
}

function restrictRecords( data, neighbors, withheld = new Set() ) {
    data.papers = data.papers.filter( ( p ) => neighbors.has( p.id ) );
    data.tasks = data.tasks.filter( ( task ) => neighbors.has( task.paperId ) );
    data.claims = data.claims.filter(
        ( claim ) => neighbors.has( claim.paperId ) && !withheld.has( claim.id ),
    );
    const claims = new Set( data.claims.map( ( claim ) => claim.id ) );
    data.reviews = data.reviews.filter( ( review ) => claims.has( review.claimId ) );
    const reviews = new Set( data.reviews.map( ( review ) => review.id ) );
    data.corrections = data.corrections.filter( ( fix ) => reviews.has( fix.reviewId ) );
    data.evidence = data.evidence.filter( ( item ) => claims.has( item.claimId ) );
    const endpoints = new Set( [ ...neighbors.keys(), ...claims ] );
    const evidence = new Set( data.evidence.map( ( item ) => item.id ) );
    data.edges = data.edges.filter(
        ( e ) =>
            endpoints.has( e.from ) &&
            endpoints.has( e.to ) &&
            e.evidenceIds.every( ( id ) => evidence.has( id ) ),
    );
    const edges = new Set( data.edges.map( ( edge ) => edge.id ) );
    data.relations = data.relations.filter(
        ( r ) =>
            neighbors.has( r.from ) &&
            neighbors.has( r.to ) &&
            r.edgeIds.every( ( id ) => edges.has( id ) ) &&
            r.sources.every( ( s ) => s.claimIds.every( ( id ) => claims.has( id ) ) ),
    );
    data.audits = data.audits.filter( ( a ) => neighbors.has( a.targetId ) || edges.has( a.targetId ) );
    data.groupNotes = data.groupNotes.filter( ( note ) => note.edgeIds.every( ( id ) => edges.has( id ) ) );
}

// Keep historical reviews reproducible even when a paper is withdrawn from the live atlas.
export function reviewData( source ) {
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
            'catalogSource',
            'originalPaperIds',
            'minimumCitationNeighbors',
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
    return validate( result );
}

// Only an independently evidenced issue-propagation edge carries a concern downstream.
// Neither a citation nor the use of a different statement from the same paper does so.
export function affectedResults( claims, edges, held = [] ) {
    const blocked = new Set( claims.filter( ( c ) => c.verdict === 'refuted' ).map( ( c ) => c.id ) );
    for ( const id of held ) blocked.add( id );
    const downstream = new Map();
    for ( const edge of edges ) {
        if ( edge.kind !== 'propagates_issue' ) continue;
        if ( !downstream.has( edge.to ) ) downstream.set( edge.to, [] );
        downstream.get( edge.to ).push( edge.from );
    }
    for ( const id of blocked ) for ( const next of downstream.get( id ) || [] ) blocked.add( next );
    return blocked;
}

// A withdrawn edition must also stay out of the local bibliography and search feed.
export const withdrawnDois = new Set( [ '10.1016/j.cma.2018.08.016' ] );

// Preserve the original extraction in reviewData. In the live reader,
// make the date of a historical gap distinct from today's evidence.
function extractionNote( text ) {
    return text
        .replace(
            'The full proof still awaits independent review.',
            'The initial extraction covered the statement and assumptions only.',
        )
        .replace(
            'The proof has not been checked in Lean or another formal system.',
            'The initial reading did not include a formal proof check.',
        )
        .replace(
            'Formal proof verification remains open.',
            'Formal verification was outside this extraction.',
        )
        .replace(
            'The atlas has not formally verified the proof.',
            'The initial extraction did not include formal verification.',
        )
        .replace(
            'A bound for the barrier denominator that is uniform in both position and horizon still awaits an independent proof.',
            'The initial review left open a uniform lower bound on the barrier denominator. Other proof methods may avoid that barrier.',
        )
        .replace(
            'Independent proof review is pending.',
            'Proof review was separate from this extraction.',
        );
}

function dateExtractionNotes( data ) {
    for ( const claim of data.claims )
        if ( claim.reviewNotes ) claim.reviewNotes = claim.reviewNotes.map( extractionNote );
    for ( const review of data.reviews ) {
        if ( !review.id.startsWith( 'review-' ) ) continue;
        if ( review.scope ) review.scope = extractionNote( review.scope );
        if ( review.notes ) review.notes = extractionNote( review.notes );
    }
    const e = data.evidence.find( ( item ) => item.id === 'evidence-N3-interior' );
    if ( e )
        e.scope = e.scope.replace(
            'The original boundary-value theorems remain unverified.',
            'This interior calculation does not establish a boundary-value theorem.',
        );
}

export function publicData( source ) {
    const data = reviewData( source );
    // A publication hold has no effect on the archived verdict or later versions.
    const withheld = affectedResults( data.claims, data.edges, [
        'E8-t8-2@1',
        'P12-t2@1',
        'P12-t6@1',
        'P20-t1@1',
        'C2-P7.1@1',
        'C2-P7.2@1',
        'H8-t2-1@1',
        'H8-t5-3@1',
        'N3-l3-8@1',
        'N2-theorem-2-5@1',
        'N2-theorem-2-7@1',
        'N2-theorem-2-9@1',
        'N2-theorem-3-12@1',
        'N2-theorem-4-5@1',
        'N2-lemma-3-3@1',
        'N2-theorem-3-8@1',
        'N2-theorem-3-13@1',
        'S15-result-2@1',
        'S15-result-4@1',
        'S15-result-5@1',
        'S15-result-6@1',
        'S15-result-1@1',
        'N9-result-1@1',
        'C2-P5.6@1',
        'C2-C5.4@1',
        'C2-C5.5@1',
        'C2-L5.2@1',
        'S12-L4.7@1',
        'S12-L4.9@1',
        'S12-L5.4@1',
        'S12-L5.5@1',
        'S02-theorem-4@1',
        'C9-t1-4@1',
        'M5-t3-1@1',
        'S12-T4.1@1',
        'S12-T5.1@1',
        'S12-T4.8@1',
        'S12-T4.10@1',
        'S12-T5.6@1',
        'F10-t3-9@1',
        'C9-t3-3@1',
        'N19-t2-9@1',
        'L12-t3-1@1',
        'L1-result-1@1',
        'C9-t1-10@1',
        'C13-t2-2@1',
        'B7-t3-5@1',
        'C7-result-2@1',
        'C7-result-5@1',
        'E1-t2-3@1',
        'E2-t2-2@1',
        'E2-t2-4@1',
        'E5-t2-4@2',
        'E5-t2-5@2',
        'E5-t3-1@1',
        'E5-t5-1@2',
        'E5-t5-2@1',
        'E5-t5-4@2',
        'E6-t6-1@2',
        'E6-t6-2@2',
        'E6-t8-2@2',
        'E6-t9-1@1',
        'E6-t9-3@2',
        'E6-t9-4@2',
        'E7-t6-1@1',
        'E8-t2-5@1',
        'E8-t2-6@1',
        'E8-t5-2@1',
        'E8-t7-1@1',
        'E8-t7-5@1',
        'F10-t3-11@1',
        'F5-t4-1@1',
        'F8-t1-6@1',
        'G1-t2-2@1',
        'G1-t2-5@1',
        'G1-t3-2@1',
        'G1-t3-3@1',
        'G1-t3-4@1',
        'G1-t3-5@1',
        'G1-t5-6@1',
        'G1-t5-7@1',
        'G2-t5-1@1',
        'G6-t1-2@1',
        'G6-t1-5@1',
        'G7-t5@1',
        'H6-t2-3@1',
        'I1-result-1@1',
        'I3-t1-1@1',
        'I7-result-1@1',
        'I7-result-3@1',
        'I7-result-4@1',
        'I7-result-5@1',
        'I8-result-1@1',
        'I8-result-2@1',
        'L1-result-2@1',
        'L12-t3-3@1',
        'M1-result-4@1',
        'M5-t2-5@1',
        'M5-t3-2@1',
        'M7-result-1@1',
        'M7-result-6@1',
        'N10-result-2@1',
        'N10-result-3@1',
        'N10-result-4@1',
        'N10-result-5@1',
        'N10-result-6@1',
        'N15-result-1@1',
        'N15-result-2@1',
        'N15-result-3@1',
        'N15-result-4@1',
        'N18-t3-5@1',
        'N18-t4-3@1',
        'N19-t2-7@1',
        'N19-t4-6@1',
        'N19-t4-7@1',
        'N19-t4-8@1',
        'N19-t4-9@1',
        'N19-t5-1@1',
        'N19-t5-4@1',
        'N19-t7-1@1',
        'N20-t3-1@1',
        'N20-t5-3@1',
        'N20-t6-3@1',
        'N4-result-1@1',
        'N7-result-1@1',
        'N7-result-2@1',
        'P12-t1@1',
        'P12-t3@1',
        'P12-t4@1',
        'P12-t5@1',
        'P18-t2-1@1',
        'P18-t2-3@1',
        'P18-t3-1@1',
        'P18-t3-2@1',
        'P18-t4-1@1',
        'P18-t4-2@1',
        'P18-t4-3@1',
        'P19-t2-1@1',
        'P19-t2-2@1',
        'P19-t2-3@1',
        'P19-t2-4@1',
        'P19-t4-1@1',
        'P19-t5-1@1',
        'P19-t5-2@1',
        'P19-t5-3@1',
        'P19-t5-4@1',
        'P19-t6-1@1',
        'P19-t6-2@1',
        'P19-t6-4@1',
        'P19-t6-5@1',
        'P19-t6-6@1',
        'P19-t6-7@1',
        'P19-t6-9@1',
        'P19-t7-1@1',
        'P20-t2@1',
        'P3-t2-24@1',
        'P6-result-1@1',
        'P6-result-6@1',
        'P7-result-1@1',
        'P7-result-4@1',
        'P9-t2-2@1',
        'P9-t2-4@1',
        'P9-t2-6@1',
        'S03-result-1@1',
        'S05-result-1@1',
        'S05-result-2@1',
        'S06-result-2@1',
        'S08-result-2@1',
        'S09-result-1@1',
        'S10-result-1@1',
        'S13-result-1@1',
        'S13-result-2@1',
        'S13-result-3@1',
        'S14-result-3@1',
        'T2-result-1@1',
        'T2-result-2@1',
        'T2-result-5@1',
        'T2-result-6@1',
        'E5-t2-6@1',
        'F4-t8-7@1',
        'F5-t6-3@1',
        'F5-t6-4@1',
        'F5-t6-5@1',
        'G8-t2-10@1',
        'G8-t2-7@1',
        'N12-result-1@1',
        'N12-result-2@1',
        'N12-result-3@1',
        'N12-result-4@1',
        'N12-result-6@1',
        'N12-result-7@1',
        'N14-t4-1@1',
    ] );
    const excluded = data.papers.filter(
        ( p ) => p.id === 'N5' || withdrawnDois.has( p.doi.toLowerCase() ),
    );
    const withdrawn = new Set( excluded.map( ( p ) => p.id ) );
    const kept = new Set( data.papers.filter( ( p ) => !withdrawn.has( p.id ) ).map( ( p ) => p.id ) );
    if ( excluded.length ) {
        data.scope.excludedDois = [
            ...new Set( [ ...( data.scope.excludedDois || [] ), ...excluded.map( ( p ) => p.doi ) ] ),
        ];
    }
    for ( const paper of data.papers ) {
        if ( !paper.theoremIndex ) continue;
        const hidden = data.claims.filter( ( c ) => c.paperId === paper.id && withheld.has( c.id ) );
        if ( !hidden.length ) continue;
        const live = new Set(
            data.claims
                .filter( ( c ) => c.paperId === paper.id && !withheld.has( c.id ) )
                .map( ( c ) => c.number ),
        );
        paper.theoremIndex = paper.theoremIndex.filter(
            ( n ) => live.has( n ) || !hidden.some( ( c ) => c.number === n ),
        );
        if ( !paper.theoremIndex.length ) delete paper.theoremIndex;
    }
    const replacements = indexedRepairs( data, withheld );
    restrictRecords( data, kept, withheld );
    dateExtractionNotes( data );
    if ( data.scope.originalPaperIds ) selectConnectedPapers( validate( data ), replacements );
    return validate( data );
}

export async function readData( location = new URL( '../src/data/atlas.json', import.meta.url ) ) {
    const source = await readFile( location, 'utf8' );
    return validate( JSON.parse( source ) );
}
