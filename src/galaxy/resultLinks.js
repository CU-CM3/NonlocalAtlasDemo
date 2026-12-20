// A citation alone cannot connect two results. Only explicit source IDs admit a jump.
export function sourceSites( planet, link ) {
    const ids = new Set(
        link.sources
            ?.filter( ( source ) => source.paperId === planet.id )
            .flatMap( ( source ) => source.claimIds || [] ),
    );
    return planet.sites.filter( ( site ) => ids.has( site.claim.id ) );
}

// Report only co-occurrence in the same record. Two separate records cannot
// establish that a source mentions both results. Keep the reader's column order.
export function comparisonEvidence( links, ends ) {
    return links.map( ( link ) => {
        const [ left, right ] = ends.map( ( end ) => sourceSites( end.planet, link ) );
        const pairs = left.flatMap( ( a ) => right.map( ( b ) => [ a, b ] ) );
        const selected = pairs.some( ( pair ) => pair.every( ( site, i ) => ends[ i ].current === site ) );
        return { link, pairs, selected };
    } );
}

function entry( planet, site ) {
    return { planet, site, key: planet.id + '/' + site.code, links: [] };
}

// Index the source lists in both directions. Record membership is symmetric
// even when the underlying paper link has a direction. Never join two lists
// from different records to infer another connection.
export function resultLinks( planets, links ) {
    const bySite = new Map();
    const records = [];
    function add( link, from, to ) {
        for ( const site of from.sites ) {
            if ( !bySite.has( site ) ) {
                bySite.set( site, { ...entry( from.planet, site ), targets: [] } );
            }
            const row = bySite.get( site );
            row.links.push( link );
            for ( const other of to.sites ) {
                let target = row.targets.find( ( item ) => item.site === other );
                if ( !target ) {
                    target = entry( to.planet, other );
                    row.targets.push( target );
                }
                target.links.push( link );
            }
        }
    }
    for ( const link of links ) {
        if ( !link.sources?.some( ( source ) => source.claimIds?.length ) ) continue;
        const [ a, b ] = [ link.from, link.to ].map( ( id ) => {
            const planet = planets.get( id );
            return { planet, sites: sourceSites( planet, link ) };
        } );
        if ( !a.sites.length || !b.sites.length || a.planet === b.planet ) continue;
        records.push( link );
        add( link, a, b );
        add( link, b, a );
    }
    // Keep all results from one paper together in the reader's original order.
    const order = ( a, b ) =>
        a.planet.id.localeCompare( b.planet.id ) ||
        a.planet.sites.indexOf( a.site ) - b.planet.sites.indexOf( b.site );
    const rows = [ ...bySite.values() ].sort( order );
    for ( const row of rows ) {
        row.targets.sort( order );
        row.groups = [];
        for ( const target of row.targets ) {
            if ( row.groups.at( -1 )?.planet !== target.planet )
                row.groups.push( { planet: target.planet, targets: [] } );
            row.groups.at( -1 ).targets.push( target );
        }
    }
    return { rows, bySite, records };
}

// For a first visit, show a result with the most records. This order is
// independent of verification status and does not rate the papers.
export function startingResult( rows ) {
    return [ ...rows ].sort(
        ( a, b ) => b.links.length - a.links.length || b.targets.length - a.targets.length,
    )[ 0 ];
}

// Both the guide and the three-map comparison start with a pair
// of results that the same source records explicitly name.
export function startingPartner( origin ) {
    if ( !origin ) return;
    return [ ...origin.targets ].sort(
        ( a, b ) =>
            b.links.length - a.links.length ||
            Number( b.planet.system === origin.planet.system ) -
                Number( a.planet.system === origin.planet.system ),
    )[ 0 ];
}
