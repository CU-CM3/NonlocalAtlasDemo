import { relationTypes } from '../paper-relations.js';
import {
    galaxyHome,
    galaxyHref as path,
    galaxyResultHref,
    isGalaxy,
    mentionHref,
} from '../router/index.js';
import { resultTypes, signals, sourceKinds, sourceSites } from './atlas.js';
import { examplePath, shortestPath } from './paths.js';
import { flightPlan } from './flightPlan.js';
import { citationSelection } from './citations.js';
import { measurement } from './distances.js';
import { startingPartner, startingResult } from './resultLinks.js';
import { resultGraph, resultPathFor } from './resultPaths.js';
import { sharedTopics } from './topics.js';
import { publicationFilters } from './publicationFilters.js';
import { bridgeSelection, directions } from './bridge.js';

const linkTypes = Object.keys( relationTypes );

export function systemPath( system ) {
    return path( 'system', system.name );
}

export function topicPath( topic, enabled ) {
    if ( !topic ) return path( 'topics' );
    const filter = filterName( enabled );
    return filter === 'all' ? path( 'topics', topic.id ) : path( 'topics', topic.id, filter );
}

export function checkPath( section = 'all', status = '', system, basis ) {
    const part = basis ? section + '.' + basis : section;
    if ( system ) return path( 'checks', part, status || 'all', system.name );
    if ( status ) return path( 'checks', part, status );
    return part === 'all' ? path( 'checks' ) : path( 'checks', part );
}

export function inspectionPath( checks, item ) {
    if ( item.system ) return checkPath( checks.section, checks.status, item.system, checks.basis );
    const result = item.count === 1 ? item.results[ 0 ] : undefined;
    return planetPath( item.planet, result );
}

function filterName( enabled ) {
    const selected = linkTypes.filter( ( type ) => !enabled || enabled.has( type ) );
    return selected.length === linkTypes.length ? 'all' : selected.join( '.' ) || 'none';
}

function readFilters( value = 'all' ) {
    const names = value === 'all' ? linkTypes : value === 'none' ? [] : value.split( '.' );
    const filters = new Set( names );
    if ( filters.size === names.length && names.every( ( type ) => linkTypes.includes( type ) ) )
        return filters;
}

export function bridgePath( first, second, enabled, direction = 'all' ) {
    const filter = filterName( enabled );
    if ( direction !== 'all' ) return path( 'between', first.name, second.name, filter, direction );
    return filter === 'all'
        ? path( 'between', first.name, second.name )
        : path( 'between', first.name, second.name, filter );
}

export function planetPath( planet, site, landed = false ) {
    const mode = landed ? 'land' : 'paper';
    return site ? path( mode, planet.id, site.section, site.claim.id ) : path( mode, planet.id );
}

// The scene and the building list use the same site objects from the planet.
export function toggleBuildingPath( planet, selected, target, landed ) {
    return planetPath( planet, target === selected ? null : target, landed );
}

export function pinPath( ids, enabled ) {
    const filter = filterName( enabled );
    return filter === 'all' ? path( 'pin', ...ids ) : path( 'pin', ...ids, filter );
}

export function neighborPath( planet, enabled, direction = 'all', area ) {
    const filter = filterName( enabled );
    if ( area ) return path( 'links', planet.id, filter, direction, area.name );
    if ( direction !== 'all' ) return path( 'links', planet.id, filter, direction );
    return filter === 'all' ? path( 'links', planet.id ) : path( 'links', planet.id, filter );
}

export function yearPath( year, enabled, system, second, subset ) {
    const parts = [ 'year', year ];
    if ( subset ) parts.push( subset.kind, subset.id );
    const filter = filterName( enabled );
    if ( filter !== 'all' || system ) parts.push( filter );
    if ( system ) parts.push( system.name );
    if ( second ) parts.push( second.name );
    return path( ...parts );
}

export function publicationPath( subset, enabled ) {
    return yearPath( subset.end, enabled, null, null, subset );
}

function choices( selected ) {
    return selected.filter( Boolean ).flatMap( ( row ) => [ row.section, row.claim.id ] );
}

export function routePath( link, selected = [] ) {
    return path( 'link', link.id, ...choices( selected ) );
}

export function comparePath( from, to, selected = [] ) {
    return path( 'compare', from, to, ...choices( selected ) );
}

// When the reader changes both menus in a burst, the other selection
// can still be waiting for a browser history write. Keep it only if it
// belongs to the same link or the same two planets in the same order.
export function resultChoice( atlas, requested, ends, side, site, link ) {
    const address = ( selected ) =>
        link
            ? routePath( link, selected )
            : comparePath( ends[ 0 ].planet.id, ends[ 1 ].planet.id, selected );
    const base = address();
    const match = requested === base || requested?.startsWith( base + '/' );
    const pair = ( match && destination( atlas, requested ).ends ) || ends;
    return address( pair.map( ( end, i ) => ( i === side ? site : end.current ) ) );
}

// One paper is sufficient. A bookmark can also retain a second paper
// and the exact position between two views on the slider.
export function mapPath( from, to, progress = 0 ) {
    if ( !from ) return path( 'maps' );
    const target = to ? [ from, to ] : [ from ];
    if ( progress === 100 ) target.push( 'year' );
    else if ( progress === 200 ) target.push( 'orbit' );
    else if ( progress ) target.push( 'at-' + progress );
    return path( 'maps', ...target );
}

function mapSelection( atlas, selected ) {
    if ( !selected.length ) {
        const row = startingResult( atlas.network.rows );
        const from = row?.planet.id || atlas.links[ 0 ]?.from || atlas.planets.keys().next().value;
        if ( !from ) return;
        const to = startingPartner( row )?.planet.id || atlas.links[ 0 ]?.to;
        return { from, to, progress: 0 };
    }
    const end = selected.at( -1 );
    let progress = 0;
    if ( !atlas.planets.has( end ) ) {
        if ( end === 'year' ) progress = 100;
        else if ( end === 'orbit' ) progress = 200;
        else if ( /^at-[1-9]\d{0,2}$/.test( end ) ) progress = Number( end.slice( 3 ) );
        else return;
        selected.pop();
    }
    if ( !selected.length || selected.length > 2 || progress > 200 ) return;
    const [ from, to ] = selected;
    if ( from === to || selected.some( ( id ) => !atlas.planets.has( id ) ) ) return;
    return { from, to, progress };
}

export function citationPath( from, to, mode, third ) {
    if ( third ) return path( 'citations', from, to, mode, third );
    return mode ? path( 'citations', from, to, mode ) : path( 'citations', from, to );
}

export function linkedPath( origin, target ) {
    return galaxyResultHref( 'linked', origin?.site, target?.site );
}

export function resultPathHref( first, second, option ) {
    return galaxyResultHref( 'result-path', first, second, option );
}

export function resultOrbitHref( route, stop = 0 ) {
    return galaxyResultHref( 'result-path', route?.start.site, route?.end.site, route?.option, stop );
}

export function recordHref( record ) {
    return record.mention
        ? mentionPath( record.planet, record.mention )
        : routePath( record.link, record.sites );
}

export function mentionPath( planet, pair, landed = false ) {
    const scope = landed ? [ 'mentions', 'land' ] : [ 'mentions' ];
    if ( !planet ) return path( ...scope );
    return pair ? mentionHref( pair.from, pair.to, landed ) : path( ...scope, planet.id );
}

// The codes on the roofs are short labels. Keep the original identifiers
// in the address so it always selects the same two records.
export function distancePath( planet, from, to, landed = false ) {
    const scope = landed ? [ 'distance', 'land' ] : [ 'distance' ];
    if ( !planet ) return path( ...scope );
    const ends = from && to ? choices( [ from, to ] ) : [];
    return path( ...scope, planet.id, ...ends );
}

// The rest of the research packet stays in this tab. A bookmark can refer
// to a result or a pair, but opening it can never add anything to a packet.
export function savedPath( first, second ) {
    return galaxyResultHref( 'saved', first, second );
}

// Each address can select at most one result from each paper. A link permits
// only results named in its sources. An independent comparison permits any result.
function setChoices( ends, parts ) {
    const used = new Set();
    for ( let i = 0; i < parts.length; i += 2 ) {
        const match = ( row ) => row.section === parts[ i ] && row.claim.id === parts[ i + 1 ];
        const end = ends.find( ( item ) => item.sites.some( match ) );
        if ( !end || used.has( end ) ) return false;
        end.current = end.sites.find( match );
        used.add( end );
    }
    return true;
}

// Include the selected lane types and the alternative number in a shared path.
function pathParts( from, to, enabled, option ) {
    const filter = filterName( enabled );
    if ( option > 1 ) return [ from, to, filter, option ];
    return filter === 'all' ? [ from, to ] : [ from, to, filter ];
}

export function tracePath( from, to, enabled, option = 1 ) {
    return path( 'path', ...pathParts( from, to, enabled, option ) );
}

function plannedStops( ids, filters, before ) {
    const name = filterName( filters );
    const stops = name === 'all' ? ids : [ name, ...ids ];
    return before ? [ 'before', ...stops ] : stops;
}

export function planPath( ids = [], filters, before = false ) {
    return path( 'plan', ...plannedStops( ids, filters, before ) );
}

export function addStopPath( { trace, filters, before }, id ) {
    const ids = before ? [ id, ...trace.ids ] : [ ...trace.ids, id ];
    return planPath( ids, filters, before );
}

export function flightMapPath( route ) {
    if ( route.custom ) return planPath( route.trace.ids, route.filters, route.before );
    return tracePath( route.from, route.to, route.filters, route.option );
}

export function flyPath( route, step = 0 ) {
    if ( !route ) return path( 'fly' );
    if ( route.custom )
        return path(
            'fly',
            'plan',
            step + 1,
            ...plannedStops( route.trace.ids, route.filters, route.before ),
        );
    const { from, to, filters, option = 1 } = route;
    if ( step ) return path( 'fly', from, to, filterName( filters ), option, step + 1 );
    return path( 'fly', ...pathParts( from, to, filters, option ) );
}

export function stopPath( route, planet, site, landed = route.landed ) {
    const { from, to, filters, option } = route;
    const result = site ? [ site.section, site.claim.id ] : [];
    const mode = landed && planet.sites.length ? [ 'land' ] : [];
    return path( 'stop', from, to, filterName( filters ), option, ...mode, planet.id, ...result );
}

function surfaceAt( atlas, parts, landed = false ) {
    const [ id, section, claim ] = parts;
    const planet = atlas.planets.get( id );
    if ( !planet || ( landed && !planet.sites.length ) ) return;
    const surface = { level: 'surface', planet, system: atlas.areas.get( planet.system ) };
    if ( landed ) surface.landed = true;
    if ( parts.length === 1 ) return surface;
    const site = planet.sites.find( ( row ) => row.section === section && row.claim.id === claim );
    if ( parts.length === 3 && site ) return { ...surface, site };
}

function examplePlanet( atlas, count ) {
    const options = [ ...atlas.planets.values() ].filter( ( p ) => p.sites.length >= count );
    const example = ( row ) => row.claim.extractionStatus === 'derived_example';
    return ( options.find( ( planet ) => planet.sites.some( example ) ) || options[ 0 ] )?.id;
}

// Reject partial IDs and claims on the wrong planet, including stale shared links.
export function destination( atlas, hash ) {
    const home = { level: 'galaxy' };
    if ( hash === galaxyHome ) return home;
    const unavailable = { ...home, unavailable: true };
    if ( !isGalaxy( hash ) ) return unavailable;
    let parts;
    try {
        parts = hash.split( '/' ).slice( 1 ).map( decodeURIComponent );
    } catch {
        return unavailable;
    }
    const [ kind, id, section, claim ] = parts;
    if ( kind === 'pin' ) {
        const pair = atlas.planets.has( section );
        const filters = readFilters( pair ? claim : section );
        if ( !filters || !atlas.planets.has( id ) || id === section || parts.length > ( pair ? 4 : 3 ) )
            return unavailable;
        return { ...home, pinned: pair ? [ id, section ] : [ id ], filters };
    }
    if ( kind === 'maps' ) {
        const maps = mapSelection( atlas, parts.slice( 1 ) );
        return maps ? { level: 'maps', maps } : unavailable;
    }
    if ( kind === 'plan' || ( kind === 'fly' && id === 'plan' ) ) {
        const flying = kind === 'fly';
        const stops = parts.slice( flying ? 3 : 1 );
        if ( !stops.length && !flying ) {
            const example = examplePath( atlas.links, atlas.planets );
            stops.push( example?.from || atlas.planets.keys().next().value );
        }
        const before = stops[ 0 ] === 'before';
        if ( before ) stops.shift();
        const filters = readFilters( atlas.planets.has( stops[ 0 ] ) ? undefined : stops.shift() );
        const plan = filters && flightPlan( atlas, stops, filters, before );
        if ( !plan ) return unavailable;
        if ( flying ) {
            if ( !/^[1-9]\d*$/.test( section ) || Number( section ) > plan.trace.legs.length )
                return unavailable;
            return { level: 'fly', voyage: { ...plan, step: Number( section ) - 1 } };
        }
        const planet = atlas.planets.get( before ? plan.from : plan.to );
        return {
            level: 'neighbors',
            plan,
            planet,
            system: atlas.areas.get( planet.system ),
            direction: 'all',
            filters,
        };
    }
    if ( kind === 'topics' && parts.length <= 3 ) {
        const { options, first } = sharedTopics( atlas );
        const topic = id === undefined ? first : options.find( ( row ) => row.id === id );
        const filters = readFilters( section );
        return topic && filters ? { level: 'topic', topic, filters } : unavailable;
    }
    if ( kind === 'year' && parts.length >= 2 ) {
        const year = Number( id );
        const limited = section === 'author' || section === 'topic';
        const subset = limited ? publicationFilters( atlas ).byKey.get( section + '/' + claim ) : null;
        if ( limited && ( !claim || !subset ) ) return unavailable;
        const [ types, area, other, extra ] = parts.slice( limited ? 4 : 2 );
        const filters = readFilters( types );
        if (
            extra !== undefined ||
            !filters ||
            !/^\d{4}$/.test( id ) ||
            !atlas.years.length ||
            year < atlas.years[ 0 ] ||
            year > atlas.years.at( -1 )
        )
            return unavailable;
        const system = atlas.areas.get( area );
        const second = atlas.areas.get( other );
        if ( area !== undefined && !system ) return unavailable;
        if ( other !== undefined && ( !second || system === second ) ) return unavailable;
        if ( subset && [ area, other ].some( ( name ) => name && !subset.firstYears.has( name ) ) )
            return unavailable;
        const view = {
            level: system && !second ? 'system' : 'galaxy',
            year,
            system,
            second,
            filters,
        };
        if ( subset ) view.subset = subset;
        return view;
    }
    if ( kind === 'checks' && parts.length <= 4 ) {
        const [ , value = 'all', filter = 'all', area ] = parts;
        const [ part, basis, extra ] = value.split( '.' );
        if ( extra !== undefined || ( basis !== undefined && !Object.hasOwn( sourceKinds, basis ) ) )
            return unavailable;
        const system = atlas.areas.get( area );
        if ( area !== undefined && !system ) return unavailable;
        if (
            !Object.hasOwn( resultTypes, part ) ||
            ( filter !== 'all' && !Object.hasOwn( signals, filter ) )
        )
            return unavailable;
        const checks = { section: part, status: filter === 'all' ? '' : filter };
        if ( basis ) checks.basis = basis;
        return { level: system ? 'system' : 'galaxy', system, checks };
    }
    if ( kind === 'system' || kind === 'between' ) {
        const system = atlas.areas.get( id );
        if ( !system ) return unavailable;
        if ( kind === 'system' && parts.length === 2 ) return { level: 'system', system };
        const second = atlas.areas.get( section );
        const filters = readFilters( parts[ 3 ] );
        const direction = parts[ 4 ] ?? 'all';
        if (
            kind === 'between' &&
            parts.length <= 5 &&
            second &&
            second !== system &&
            filters &&
            ( direction === 'all' || Object.hasOwn( directions, direction ) )
        )
            return {
                level: 'bridge',
                system,
                second,
                filters,
                bridge: bridgeSelection( atlas, system, second, filters, direction ),
            };
    }
    if ( kind === 'links' && parts.length >= 2 && parts.length <= 5 ) {
        const planet = atlas.planets.get( id );
        const filters = readFilters( section );
        const area = atlas.areas.get( parts[ 4 ] );
        const direction = claim ?? 'all';
        if ( !planet || !filters || ( parts.length === 5 && !area ) ) return unavailable;
        if ( ![ 'all', 'out', 'in', 'shared' ].includes( direction ) ) return unavailable;
        return {
            level: 'neighbors',
            planet,
            system: atlas.areas.get( planet.system ),
            filters,
            direction,
            area,
        };
    }
    if ( kind === 'paper' ) return surfaceAt( atlas, parts.slice( 1 ) ) || unavailable;
    if ( kind === 'land' ) {
        const source = parts.length > 1 ? parts.slice( 1 ) : [ examplePlanet( atlas, 1 ) ];
        return surfaceAt( atlas, source, true ) || unavailable;
    }
    if ( kind === 'distance' ) {
        const landed = id === 'land';
        const source = parts.slice( landed ? 2 : 1 );
        if ( ![ 0, 1, 5 ].includes( source.length ) ) return unavailable;
        const surface = surfaceAt( atlas, [ source[ 0 ] ?? examplePlanet( atlas, 2 ) ], landed );
        if ( !surface || surface.planet.sites.length < 2 ) return unavailable;
        const site = ( i ) =>
            surface.planet.sites.find(
                ( row ) => row.section === source[ i ] && row.claim.id === source[ i + 1 ],
            );
        const from = site( 1 ),
            to = site( 3 );
        if ( source.length === 5 && ( !from || !to ) ) return unavailable;
        const measure = measurement( surface.planet, from, to );
        return measure ? { ...surface, measure } : unavailable;
    }
    if ( kind === 'mentions' ) {
        const landed = id === 'land';
        const source = parts.slice( landed ? 2 : 1 );
        if ( ![ 0, 1, 5 ].includes( source.length ) ) return unavailable;
        const example = ( pair ) => pair.from.claim.extractionStatus === 'derived_example';
        const planet = source.length
            ? atlas.planets.get( source[ 0 ] )
            : atlas.mentionPlanets.find( ( p ) => p.mentions.some( example ) ) || atlas.mentionPlanets[ 0 ];
        if ( !planet?.mentions.length ) return unavailable;
        const mention =
            source.length === 5
                ? planet.mentions.find(
                      ( { from, to } ) =>
                          from.section === source[ 1 ] &&
                          from.claim.id === source[ 2 ] &&
                          to.section === source[ 3 ] &&
                          to.claim.id === source[ 4 ],
                  )
                : planet.mentions.find( example ) || planet.mentions[ 0 ];
        if ( !mention ) return unavailable;
        return { ...surfaceAt( atlas, [ planet.id ], landed ), mention };
    }
    if ( kind === 'saved' && [ 1, 4, 7 ].includes( parts.length ) ) {
        const start = surfaceAt( atlas, parts.slice( 1, 4 ) );
        const end = surfaceAt( atlas, parts.slice( 4 ) );
        if ( parts.length > 1 && !start?.site ) return unavailable;
        if ( parts.length === 7 && ( !end?.site || start.planet === end.planet ) ) return unavailable;
        return { level: 'saved', start: start?.site, end: end?.site };
    }
    if ( kind === 'result-path' ) {
        const orbit = parts[ 1 ] === 'orbit';
        const number = parts[ 2 ] ?? '1';
        const ids = parts.slice( orbit ? 3 : 1 );
        if ( ![ 0, 3, 6, 7 ].includes( ids.length ) ) return unavailable;
        if ( orbit && !/^[1-9]\d*$/.test( number ) ) return unavailable;
        if ( ids.length === 7 && !/^[1-9]\d*$/.test( ids[ 6 ] ) ) return unavailable;
        const index = resultGraph( atlas );
        const endpoint = ( i ) => index.bySite.get( surfaceAt( atlas, ids.slice( i, i + 3 ) )?.site );
        const start = ids.length ? endpoint( 0 ) : index.first;
        const end = ids.length >= 6 ? endpoint( 3 ) : undefined;
        if ( !start || ( ids.length >= 6 && !end ) ) return unavailable;
        const resultPath = resultPathFor( index, start, end, Number( ids[ 6 ] || 1 ) );
        if ( !resultPath ) return unavailable;
        const view = { level: 'result-path', resultPath };
        if ( !orbit ) return view;
        const stop = Number( number ) - 1;
        return resultPath.nodes[ stop ] ? { ...view, resultStop: stop } : unavailable;
    }
    if ( kind === 'linked' && [ 1, 4, 7 ].includes( parts.length ) ) {
        const { rows, bySite } = atlas.network;
        const result = ( index ) => surfaceAt( atlas, parts.slice( index, index + 3 ) )?.site;
        const origin = parts.length === 1 ? startingResult( rows ) : bySite.get( result( 1 ) );
        if ( !origin ) return unavailable;
        const other = result( 4 );
        const target =
            parts.length === 7
                ? origin.targets.find( ( row ) => row.site === other )
                : origin.targets[ 0 ];
        return target ? { level: 'linked', linked: { origin, target } } : unavailable;
    }
    if ( kind === 'citations' && parts.length >= 3 && parts.length <= 5 ) {
        const [ , from, to, mode, third ] = parts;
        const citations = citationSelection( atlas, from, to, mode, third );
        return citations ? { level: 'citations', from, to, citations } : unavailable;
    }
    if ( kind === 'compare' && [ 3, 5, 7 ].includes( parts.length ) ) {
        const [ , from, to ] = parts;
        if ( from === to || !atlas.planets.has( from ) || !atlas.planets.has( to ) ) return unavailable;
        const ends = [ from, to ].map( ( key ) => {
            const planet = atlas.planets.get( key );
            return { planet, sites: planet.sites };
        } );
        if ( !setChoices( ends, parts.slice( 3 ) ) ) return unavailable;
        return { level: 'compare', from, to, ends };
    }
    if ( kind === 'link' && [ 2, 4, 6 ].includes( parts.length ) ) {
        const link = atlas.byId.get( id );
        if ( !link ) return unavailable;
        const ends = [ link.from, link.to ].map( ( key ) => {
            const planet = atlas.planets.get( key );
            const sites = sourceSites( planet, link );
            return { planet, sites, current: sites[ 0 ] };
        } );
        if ( !setChoices( ends, parts.slice( 2 ) ) ) return unavailable;
        return { level: 'link', link, ends };
    }
    if ( kind === 'fly' && parts.length === 1 ) {
        const example = examplePath( atlas.links, atlas.planets );
        if ( !example ) return unavailable;
        return destination( atlas, flyPath( example ) );
    }
    if (
        ( kind === 'path' && parts.length >= 3 && parts.length <= 5 ) ||
        ( kind === 'fly' && parts.length >= 3 && parts.length <= 6 ) ||
        ( kind === 'stop' && [ 6, 7, 8, 9 ].includes( parts.length ) )
    ) {
        const [ , from, to, filter = 'all', index = '1' ] = parts;
        if ( from === to || !atlas.planets.has( from ) || !atlas.planets.has( to ) ) return unavailable;
        const option = Number( index );
        if ( !/^[1-9]\d*$/.test( index ) || !Number.isSafeInteger( option ) ) return unavailable;
        const filters = readFilters( filter );
        if ( !filters ) return unavailable;
        const links = atlas.links.filter( ( link ) => filters.has( link.type ) );
        const trace = shortestPath( links, from, to, option );
        if ( option > 1 && option > trace.count ) return unavailable;
        const route = { from, to, filters, option, trace };
        if ( kind === 'path' ) return { level: 'path', ...route };
        if ( kind === 'fly' ) {
            const leg = parts[ 5 ] ?? '1';
            if ( !/^[1-9]\d*$/.test( leg ) || Number( leg ) > trace.legs.length ) return unavailable;
            return { level: 'fly', voyage: { ...route, step: Number( leg ) - 1 } };
        }
        const landed = parts.length % 2 === 1 && parts[ 5 ] === 'land';
        const surface = surfaceAt( atlas, parts.slice( landed ? 6 : 5 ), landed );
        const step = trace.ids.indexOf( surface?.planet.id );
        if ( !trace.count || step < 0 ) return unavailable;
        const itinerary = { ...route, step };
        if ( landed ) itinerary.landed = true;
        return { ...surface, itinerary };
    }
    return unavailable;
}
