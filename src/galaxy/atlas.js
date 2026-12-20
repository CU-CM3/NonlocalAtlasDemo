import { contributions, confidenceLabels, resultCode } from '../contributions.js';
import { paperGroupName, paperGroupTones } from '../paper-groups.js';
import { groupLinks } from '../paper-group-connections.js';
import { groupConnections, importanceScore, pairKey, relationTypes } from '../paper-relations.js';
import { planetSurfaces } from './worlds.js';
import { resultLinks } from './resultLinks.js';
import { textMentions } from './mentions.js';
import { buildingRecord, buildingTypes, designByKey, textTitle } from './resultLabels.js';
export { sourceSites, comparisonEvidence } from './resultLinks.js';

// The light of a star identifies a research area. Only buildings encode confidence.
const starlight = {
    sage: '#78f3d5',
    blue: '#76cbff',
    clay: '#ff965f',
    violet: '#c4a2ff',
    gold: '#ffd075',
};

export const signals = {
    unchecked: { color: '#e3edf6', symbol: '○' },
    inconclusive: { color: '#a7b1c4', symbol: '?' },
    concern: { color: '#ffab82', symbol: '!' },
    refuted: { color: '#ff6e74', symbol: '×' },
    positive: { color: '#32ce97', symbol: '≈' },
    fixed: { color: '#c1f88a', symbol: '△' },
    supported: { color: '#79ecb5', symbol: '+' },
    expert: { color: '#cd9bff', symbol: '✧' },
    lean: { color: '#86bcff', symbol: '✓' },
    reproducible: { color: '#64b6ff', symbol: '▶' },
};

// Match the paper map's hues, with more light for the night background.
// The strokes remain distinguishable when the viewer cannot see their colors.
export const lanes = {
    citation: { color: '#84c3ff', dash: '' },
    framework: { color: '#ff8d9b', dash: '12 4' },
    problem: { color: '#ffcf6d', dash: '2 5' },
    comparison: { color: '#60e2c7', dash: '9 4 2 4' },
};
export const types = Object.keys( relationTypes );
export const sections = { theory: 'Theory', numerical: 'Numerical' };
export const checkSections = {
    all: 'All results',
    theory: 'Theory',
    theorem: 'Theorem records',
    indexed: 'Indexed theorems',
    numerical: 'Numerical',
};
export const resultTypes = {
    ...checkSections,
    ...Object.fromEntries( [ ...designByKey ].map( ( [ key, type ] ) => [ key, type.name ] ) ),
};

// Source coverage and verification answer different questions. Treat older
// extraction tags consistently with the result reader, without promoting an
// abstract, a section excerpt or an Atlas example to a full statement.
export const sourceKinds = {
    text: 'Full text',
    abstract: 'Abstract',
    excerpt: 'Publisher excerpt',
    example: 'Atlas example',
    other: 'Other or unspecified',
};
function sourceKind( site ) {
    switch ( site.claim.extractionStatus ) {
        case 'source_extracted':
        case 'full_text_statement':
            return 'text';
        case 'abstract_contribution':
            return 'abstract';
        case 'source_excerpt':
            return 'excerpt';
        case 'derived_example':
            return 'example';
        default:
            return 'other';
    }
}

export function matchesSection( site, section ) {
    if ( section === 'theorem' ) return site.building.shape === 'tower';
    if ( section === 'indexed' ) return site.building.indexed;
    const type = designByKey.get( section );
    if ( type ) return site.building.design === type.design;
    return !section || section === 'all' || site.section === section;
}

export function labelFor( paper ) {
    return paper.mapLabel || paper.shortTitle || paper.title;
}

export function countLabel( n, noun ) {
    return n + ' ' + noun + ( n === 1 ? '' : 's' );
}

function buildings( data, paper, matches ) {
    const results = contributions( data, paper.id );
    return Object.keys( sections ).flatMap( ( section ) =>
        results[ section ].map( ( row, index ) => ( {
            ...row,
            section,
            textTitle: textTitle( row.claim.title ),
            building: buildingRecord( row.claim, section, paper.theoremIndex ),
            code: resultCode( section, index ),
            signal: signals[ row.status ],
            statusLabel: confidenceLabels[ row.status ],
            match: matches.has( section + '/' + row.claim.id ),
        } ) ),
    );
}

// Two results can appear in the same Atlas record about a pair of papers.
// Use only the local result IDs. Hiding the other paper or a link type
// must not move buildings across this planet.
function groupedSources( data, paperId ) {
    const groups = [];
    for ( const link of data.relations || [] ) {
        if ( link.visibility !== 'public' ) continue;
        const local = new Set(
            link.sources
                ?.filter( ( source ) => source.paperId === paperId )
                .flatMap( ( source ) => source.claimIds || [] ),
        );
        if ( local.size > 1 ) groups.push( [ ...local ] );
    }
    return groups;
}

const compareLinks = ( a, b ) =>
    importanceScore( b ) - importanceScore( a ) ||
    types.indexOf( a.type ) - types.indexOf( b.type ) ||
    a.id.localeCompare( b.id );

export function resultSummary( sites ) {
    return {
        sites,
        checks: breakdown( sites ),
        hasAiReview: sites.some( ( site ) =>
            site.assessments.some( ( review ) => review.method === 'ai_review' ),
        ),
    };
}

// Work from the same public subset as the other two maps. Never load candidate papers here.
export function galaxyAtlas( data, papers, links, matches = [] ) {
    const tones = paperGroupTones( data.papers );
    const surfaces = planetSurfaces( data );
    const matching = new Set( matches.map( ( row ) => row.section + '/' + row.claim.id ) );
    const areas = new Map();
    const planets = new Map();
    for ( const paper of papers ) {
        const name = paperGroupName( paper );
        if ( !areas.has( name ) ) {
            areas.set( name, { name, color: starlight[ tones.get( name ) ], planets: [], paperIds: [] } );
        }
        const area = areas.get( name );
        const sites = buildings( data, paper, matching );
        const planet = {
            id: paper.id,
            paper,
            system: name,
            color: area.color,
            surface: surfaces.get( paper.id ),
            name: labelFor( paper ),
            mentions: textMentions( sites ),
            sourceGroups: groupedSources( data, paper.id ),
            ...resultSummary( sites ),
            matches: sites.filter( ( site ) => site.match ).length,
        };
        planets.set( paper.id, planet );
        area.planets.push( planet );
    }
    const systems = [ ...areas.values() ];
    for ( const system of systems ) {
        system.planets.sort( ( a, b ) => a.paper.year - b.paper.year || a.id.localeCompare( b.id ) );
        system.paperIds = system.planets.map( ( planet ) => planet.id );
        system.matches = system.planets.reduce( ( n, planet ) => n + planet.matches, 0 );
    }
    const allLinks = links
        .filter( ( link ) => planets.has( link.from ) && planets.has( link.to ) )
        .sort( compareLinks );
    const byId = new Map( allLinks.map( ( link ) => [ link.id, link ] ) );
    // A bibliography check covers one citation. It does not rate either
    // endpoint, other links between the papers or any of their results.
    const referenceChecks = new Map();
    for ( const check of data.audits || [] ) {
        if ( check.visibility !== 'public' || check.targetType !== 'edge' ) continue;
        const link = byId.get( check.targetId );
        if ( link?.type !== 'citation' ) continue;
        if ( !referenceChecks.has( link.id ) ) referenceChecks.set( link.id, [] );
        referenceChecks.get( link.id ).push( check );
    }
    const items = new Map( papers.map( ( paper ) => [ paper.id, paper ] ) );
    const sites = systems.flatMap( ( system ) => system.planets.flatMap( ( planet ) => planet.sites ) );
    const years = [ ...new Set( papers.map( ( paper ) => paper.year ) ) ].sort( ( a, b ) => a - b );
    const network = resultLinks( planets, allLinks );
    return {
        systems,
        areas,
        planets,
        sites,
        items,
        // Keep the same vocabulary when a reader narrows the map.
        // Only papers on this map can supply a matching passage.
        topicKeywords: data.papers.flatMap( ( paper ) => paper.keywords || [] ),
        links: allLinks,
        byId,
        years,
        referenceChecks,
        network,
        mentionPlanets: systems.flatMap( ( system ) =>
            system.planets.filter( ( planet ) => planet.mentions.length ),
        ),
    };
}

export function systemDirection( link, first ) {
    if ( !relationTypes[ link.type ].directed ) return 'undirected';
    return first.paperIds.includes( link.from ) ? 'forward' : 'reverse';
}

export function systemFlows( links, first ) {
    const flow = { forward: 0, reverse: 0, undirected: 0 };
    for ( const link of links ) flow[ systemDirection( link, first ) ]++;
    return flow;
}

export function routesFor( atlas, enabled ) {
    const links = atlas.links.filter( ( link ) => enabled.has( link.type ) );
    const bundles = groupLinks( atlas.systems, links, enabled ).map( ( group ) => ( {
        ...group,
        first: atlas.systems[ group.from ],
        second: atlas.systems[ group.to ],
        flow: systemFlows( group.links, atlas.systems[ group.from ] ),
    } ) );
    return { links, bundles, pairs: groupConnections( links ), enabled };
}

export function nearbyLinks( routes, view ) {
    if ( view.linked ) return view.linked.origin.links;
    if ( view.citations ) return view.citations.current?.pairs.flat() || [];
    if ( view.neighbors ) return view.neighbors.links;
    if ( view.level === 'compare' ) return routes.pairs.get( pairKey( view ) ) || [];
    if ( view.link ) return routes.pairs.get( pairKey( view.link ) ) || [];
    if ( view.planet )
        return routes.links.filter(
            ( link ) => link.from === view.planet.id || link.to === view.planet.id,
        );
    if ( view.second )
        return (
            routes.bundles.find(
                ( { first, second } ) =>
                    ( first === view.system && second === view.second ) ||
                    ( first === view.second && second === view.system ),
            )?.links || []
        );
    if ( view.system )
        return routes.links.filter(
            ( link ) =>
                view.system.paperIds.includes( link.from ) || view.system.paperIds.includes( link.to ),
        );
    return routes.links;
}

// Count records and neighboring planets separately. Parallel records retain their
// direction and source, even if another record connects the same two papers.
export function neighborhood( atlas, routes, { planet, direction, area } ) {
    const counts = { all: 0, out: 0, in: 0, shared: 0 };
    const peers = new Map();
    for ( const link of nearbyLinks( routes, { planet } ) ) {
        const fromHere = link.from === planet.id;
        const other = atlas.planets.get( fromHere ? link.to : link.from );
        const flow = !relationTypes[ link.type ].directed ? 'shared' : fromHere ? 'out' : 'in';
        if ( !area || area.name === other.system ) {
            counts.all++;
            counts[ flow ]++;
        }
        if ( direction !== 'all' && direction !== flow ) continue;
        if ( !peers.has( other.id ) ) peers.set( other.id, { planet: other, links: [] } );
        peers.get( other.id ).links.push( link );
    }
    // Keep the same area order and publication order as the systems on the map.
    const areas = atlas.systems.map( ( system ) => ( {
        system,
        rows: system.paperIds.map( ( id ) => peers.get( id ) ).filter( Boolean ),
    } ) );
    const groups = areas.filter( ( item ) => item.rows.length && ( !area || item.system === area ) );
    const rows = groups.flatMap( ( group ) => group.rows );
    const links = rows.flatMap( ( row ) => row.links );
    return { counts, areas, groups, rows, links, total: peers.size };
}

// A sector is a fraction of the results in the selected section. Keep the
// denominator fixed when a status is selected. There is no paper-level score.
export function breakdown( sites, status ) {
    const counts = new Map();
    for ( const site of sites ) counts.set( site.status, ( counts.get( site.status ) || 0 ) + 1 );
    const sectors = [];
    let start = 0;
    for ( const key of Object.keys( signals ) ) {
        const n = counts.get( key );
        if ( !n ) continue;
        sectors.push( { key, start, n, signal: signals[ key ], label: confidenceLabels[ key ] } );
        start += n;
    }
    const results = status ? sites.filter( ( site ) => site.status === status ) : sites;
    return { total: sites.length, count: results.length, sectors, results };
}

// Keep all plots in place and retain their original numbers. The same section
// and status rules apply to the checks chart, the panel and the selected pins.
export function buildingHighlights( planet, filter = {} ) {
    const { section = 'all', status = '', basis = '', matchesOnly = false } = filter;
    const source = planet.sites.filter(
        ( site ) => ( !matchesOnly || site.match ) && ( !basis || sourceKind( site ) === basis ),
    );
    const distinct = source.some(
        ( site ) => site.building.shape === 'tower' && !site.building.indexed,
    );
    const options = Object.entries( checkSections )
        .filter( ( [ key ] ) => key !== 'indexed' || distinct || section === 'indexed' )
        .map( ( [ key, name ] ) => ( {
            key,
            name,
            count: source.filter( ( site ) => matchesSection( site, key ) ).length,
        } ) )
        .filter(
            ( item ) =>
                item.key === 'all' ||
                item.key === section ||
                ( item.count > 0 && item.count < source.length ),
        );
    const designs = buildingTypes( source, section )
        .map( ( { section: part, groups } ) => ( {
            section: part,
            groups: groups.filter( ( row ) => row.key === section || row.sites.length < source.length ),
        } ) )
        .filter( ( part ) => part.groups.length );
    const active = section !== 'all' || !!status || !!basis || matchesOnly;
    const subset = source.filter( ( site ) => matchesSection( site, section ) );
    const stats = breakdown( subset, status );
    const label = [
        matchesOnly && 'Search results',
        section !== 'all' && resultTypes[ section ],
        basis && sourceKinds[ basis ],
        confidenceLabels[ status ],
    ]
        .filter( Boolean )
        .join( ' · ' );
    return { ...stats, active, label, options, designs, section, status, basis, matchesOnly };
}

export function resultChecks( atlas, { section, status, basis = '' }, system, matchesOnly ) {
    const groups = system ? [ system ] : atlas.systems;
    const byKey = new Map();
    const rows = [];
    const checked = [];
    const sources = new Map();
    for ( const area of groups ) {
        const areaSites = [];
        for ( const planet of area.planets ) {
            const sites = [];
            for ( const site of planet.sites ) {
                if ( ( matchesOnly && !site.match ) || !matchesSection( site, section ) ) continue;
                const key = sourceKind( site );
                sources.set( key, ( sources.get( key ) || 0 ) + 1 );
                if ( !basis || key === basis ) sites.push( site );
            }
            const item = { key: 'p-' + planet.id, planet, ...breakdown( sites, status ) };
            byKey.set( item.key, item );
            if ( system ) rows.push( item );
            areaSites.push( ...sites );
        }
        const group = { key: 's-' + area.name, system: area, ...breakdown( areaSites, status ) };
        byKey.set( group.key, group );
        if ( !system ) rows.push( group );
        checked.push( ...areaSites );
    }
    return {
        section,
        status,
        basis,
        sources,
        matchesOnly,
        byKey,
        rows,
        ...breakdown( checked, status ),
    };
}
