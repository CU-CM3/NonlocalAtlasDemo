import { confidenceExplanations, confidenceLabels } from '../contributions.js';
import { relationTypes } from '../paper-relations.js';
import { safeExternalUrl } from '../reading.js';
import { lanes, routesFor, signals, sourceSites, types } from './atlas.js';
import { coordinates, geography } from './geography.js';
import { jointSources, sharedPassages } from './distances.js';
import { planetScale } from './planetSizes.js';
import {
    bridgePath,
    comparePath,
    distancePath,
    linkedPath,
    mentionPath,
    neighborPath,
    planetPath,
    publicationPath,
    routePath,
    systemPath,
    topicPath,
} from './location.js';
import { mentionFields } from './mentions.js';
import { sharedTopics, topicFields } from './topics.js';
import { publicationFilters } from './publicationFilters.js';

// A mixed contribution can have two buildings, with different checks.
const resultId = ( site ) => site.section + '/' + site.claim.id;
const linkIds = ( links ) => links.map( ( link ) => link.id );

// Round only the export. Keep the full precision for placement and
// picking. Different browsers can round a final trig operation differently.
const round = ( value ) => Number( value.toFixed( 6 ) );

function result( planet, site, index ) {
    const { claim, code, status, section } = site;
    const { latitude, longitude } = coordinates( geography( planet ).normals[ index ] );
    return {
        id: resultId( site ),
        paperId: planet.id,
        claimId: claim.id,
        section,
        code,
        latitudeDegrees: round( latitude ),
        longitudeDegrees: round( longitude ),
        building: site.building.shape,
        design: site.building.design,
        buildingLabel: site.building.label,
        labelSource: site.building.via,
        numberedResults: site.building.names,
        inTheoremIndex: site.building.indexed,
        kind: claim.claimKind,
        number: claim.number,
        title: claim.title,
        // The reader expands some paper IDs to names. Keep the exact fields
        // used for term matching so every highlight works in this file alone.
        statement: claim.statement,
        assumptions: claim.assumptions,
        importance: claim.importance,
        scope: claim.scope,
        status,
        assessmentMethods: [ ...new Set( site.assessments.map( ( row ) => row.method ) ) ],
        source: {
            kind: claim.extractionStatus,
            version: claim.sourceVersion,
            locator: claim.locator,
            url: safeExternalUrl( claim.sourceUrl ),
        },
        hash: planetPath( planet, site ),
        landingHash: planetPath( planet, site, true ),
    };
}

// These are all local pairs, including the ones with no match. A
// placement stays the same when the current selection omits a paper.
// Never export link IDs outside that selection.
function localPairs( atlas, planet ) {
    return geography( planet ).pairs.map( ( pair ) => {
        const { a, b, direct, listed, shared, section } = pair;
        return {
            paperId: planet.id,
            results: [ resultId( a ), resultId( b ) ],
            angleDegrees: round( pair.angle ),
            placementWeight: round( pair.pull ),
            mentionedBy: direct.map( ( item ) => resultId( item.from ) ),
            listedTogether: listed,
            linkIds: linkIds( jointSources( planet, pair, atlas.links ) ),
            commonSection: section,
            sharedTerms: shared.map( ( item ) => ( {
                term: item.term,
                matches: sharedPassages( pair, item ).map( ( { field, index, text, marks } ) => {
                    const { start, end } = marks[ 0 ];
                    return { field, index, start, end, text: text.slice( start, end ) };
                } ),
            } ) ),
            hash: distancePath( planet, a, b ),
            landingHash: distancePath( planet, a, b, true ),
        };
    } );
}

function referenceCheck( { id, method, reviewer, checkedAt, result, locator, source, notes } ) {
    return {
        id,
        method,
        reviewer,
        checkedAt,
        result,
        locator,
        source: safeExternalUrl( source ),
        notes,
    };
}

function paperLink( atlas, link ) {
    const { id, from, to, type, basis, label, detail, sources = [] } = link;
    return {
        id,
        from,
        to,
        type,
        directed: relationTypes[ type ].directed,
        basis,
        label,
        detail,
        sources: sources.map( ( { paperId, claimIds = [], locator, url } ) => ( {
            paperId,
            claimIds,
            locator,
            url: safeExternalUrl( url ),
        } ) ),
        referenceChecks: ( atlas.referenceChecks.get( id ) || [] ).map( referenceCheck ),
        hash: routePath( link ),
    };
}

// Keep the order of each source record. Do not join source lists across
// records, even when the same two papers occur on both lists.
function pairs( atlas, link ) {
    const left = sourceSites( atlas.planets.get( link.from ), link );
    const right = sourceSites( atlas.planets.get( link.to ), link );
    const rows = [];
    for ( const a of left )
        for ( const b of right ) {
            rows.push( {
                linkId: link.id,
                results: [ resultId( a ), resultId( b ) ],
                hash: routePath( link, [ a, b ] ),
                compareHash: comparePath( link.from, link.to, [ a, b ] ),
                linkedHash: linkedPath( atlas.network.bySite.get( a ), atlas.network.bySite.get( b ) ),
            } );
        }
    return rows;
}

function key( atlas ) {
    const statuses = [ ...new Set( atlas.sites.map( ( site ) => site.status ) ) ];
    return {
        hashes: 'Append a hash to the Atlas page address to open a map view.',
        bundles:
            'Forward goes from the first system to the second. Reverse goes from the second to the first.',
        paperLinks:
            'Only paperLinks count as links. A reference check concerns the citation alone.',
        radiusScale:
            'In the galaxy and star systems a paper with six buildings has unit radius. The radius increases with buildingCount.',
        design: 'The design distinguishes theorems from other theoretical results. Equipment beside a dish follows the numbered figure, table, example or algorithm. A combined record uses one building.',
        coordinates:
            'On the unrotated globe, north is up. Zero longitude faces the reader. East is to the right. Landing groups the same results by type.',
        surfacePairs:
            'Each pair on one paper occurs once. The angle at the planet center measures the shorter arc. Distance does not measure evidence or agreement.',
        placementWeight:
            'A text mention has weight 1. Otherwise a joint listing has weight 0.64. Shared sections and words have less weight. Each position depends on all pairs on the planet.',
        mentionedBy:
            'Each listed result mentions the other one. A mention can describe a limitation.',
        listedTogether:
            'A public paper link lists both local results. Only link IDs inside the selection appear here.',
        sharedTerms:
            'Matches follow the order of the two result IDs. Read the named field in the corresponding results entry. The Atlas can expand paper IDs to names. An index selects an array item, starting at zero.',
        sourcePairs:
            'One record names both results. Their order follows the papers in that record. This does not establish a proof dependency.',
        mentions:
            'A passage in the first result names the second. The passage can limit the use of that result.',
        topics: 'Atlas text contains the same term. A link between these papers can concern a different topic.',
        authorNames:
            'Each paper lists the exact author name. Different people can have the same name.',
        marks: 'Offsets count UTF-16 code units. Start at zero. Exclude the end position.',
        checks: 'Each check applies to one result version. AI assessments are provisional.',
        mentionFields,
        topicFields,
        linkTypes: Object.fromEntries(
            types.map( ( type ) => [ type, { ...relationTypes[ type ], ...lanes[ type ] } ] ),
        ),
        statuses: Object.fromEntries(
            statuses.map( ( status ) => [
                status,
                {
                    ...signals[ status ],
                    label: confidenceLabels[ status ],
                    description: confidenceExplanations[ status ],
                },
            ] ),
        ),
    };
}

// Export the current paper set. A camera move, a text highlight or a
// temporary line filter must not change the available source records.
export function mapRecords( atlas ) {
    const planets = atlas.systems.flatMap( ( system ) => system.planets );
    const { bundles } = routesFor( atlas, new Set( types ) );
    const filters = publicationFilters( atlas );
    return {
        format: 'nonlocal-atlas.galaxy-relations',
        version: 1,
        key: key( atlas ),
        systems: atlas.systems.map( ( system ) => ( {
            name: system.name,
            color: system.color,
            paperIds: system.paperIds,
            hash: systemPath( system ),
        } ) ),
        papers: planets.map( ( planet ) => ( {
            id: planet.id,
            system: planet.system,
            label: planet.name,
            title: planet.paper.title,
            authors: planet.paper.authors,
            doi: planet.paper.doi,
            year: planet.paper.year,
            core: planet.paper.tier === 'core',
            buildingCount: planet.sites.length,
            radiusScale: round( planetScale( planet ) ),
            hash: planetPath( planet ),
            landingHash: planet.sites.length ? planetPath( planet, null, true ) : undefined,
            linksHash: neighborPath( planet ),
        } ) ),
        results: planets.flatMap( ( planet ) =>
            planet.sites.map( ( site, index ) => result( planet, site, index ) ),
        ),
        surfacePairs: planets.flatMap( ( planet ) => localPairs( atlas, planet ) ),
        bundles: bundles.map( ( { first, second, flow, links } ) => ( {
            first: first.name,
            second: second.name,
            flow,
            linkIds: linkIds( links ),
            hash: bridgePath( first, second ),
        } ) ),
        paperLinks: atlas.links.map( ( link ) => paperLink( atlas, link ) ),
        sourcePairs: atlas.network.records.flatMap( ( link ) => pairs( atlas, link ) ),
        mentions: planets.flatMap( ( planet ) =>
            planet.mentions.map( ( item ) => ( {
                paperId: planet.id,
                from: resultId( item.from ),
                to: resultId( item.to ),
                number: item.number,
                passages: item.quotes,
                hash: mentionPath( planet, item ),
            } ) ),
        ),
        authorNames: filters.authors.map( ( item ) => ( {
            name: item.label,
            paperIds: [ ...item.matches.keys() ],
            timelineHash: publicationPath( item ),
        } ) ),
        topics: sharedTopics( atlas ).options.map( ( topic ) => ( {
            id: topic.id,
            label: topic.label,
            matches: topic.rows.map( ( { planet, quotes } ) => ( {
                paperId: planet.id,
                passages: quotes,
            } ) ),
            linkIds: linkIds( topic.links ),
            hash: topicPath( topic ),
            timelineHash: publicationPath( filters.byKey.get( 'topic/' + topic.id ) ),
        } ) ),
    };
}
