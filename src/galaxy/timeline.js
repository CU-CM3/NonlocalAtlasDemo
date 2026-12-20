// The timeline uses publication years. An edge becomes visible when both papers
// are in scope. Its source can refer to a manuscript with an earlier date.
export function publicationSlice( atlas, { year, system, second, subset } ) {
    const visible = new Set();
    const arrivals = new Set();
    const counts = new Map();
    const records = [];
    const byYear = new Map();
    const systems = subset
        ? atlas.systems.filter( ( area ) => subset.firstYears.has( area.name ) )
        : atlas.systems;
    for ( const area of systems ) {
        let count = 0;
        const active = !system || system === area || second === area;
        for ( const planet of area.planets ) {
            if ( subset && !subset.matches.has( planet.id ) ) continue;
            const date = planet.paper.year;
            if ( date === year ) arrivals.add( planet.id );
            if ( date <= year ) {
                visible.add( planet.id );
                count++;
                if ( active ) records.push( planet );
            }
            if ( active ) {
                if ( !byYear.has( date ) ) byYear.set( date, new Map() );
                const row = byYear.get( date );
                row.set( area, ( row.get( area ) || 0 ) + 1 );
            }
        }
        counts.set( area.name, count );
    }
    const series = [ ...byYear ]
        .map( ( [ date, groups ] ) => ( {
            year: date,
            groups: [ ...groups ],
            count: [ ...groups.values() ].reduce( ( sum, n ) => sum + n, 0 ),
        } ) )
        .sort( ( a, b ) => a.year - b.year );
    records.sort( ( a, b ) => b.paper.year - a.paper.year || a.id.localeCompare( b.id ) );
    const links = atlas.links.filter( ( link ) => visible.has( link.from ) && visible.has( link.to ) );
    return {
        year,
        systems,
        subset,
        start: atlas.years[ 0 ],
        end: atlas.years.at( -1 ),
        series,
        visible,
        arrivals,
        counts,
        records,
        links,
    };
}

// Use the full system camera when every match is in one system. The
// controls still cover the original timeline and all its filter choices.
export function publicationScene( view ) {
    if ( !view.subset || view.system || view.timeline?.systems.length !== 1 ) return view;
    return { ...view, level: 'system', system: view.timeline.systems[ 0 ] };
}

// Keep the scale fixed during a drag. A switch of name or topic can
// preserve a year outside the group's dates. Include that date too.
export function publicationRange( { year, subset, start, end }, previous ) {
    if ( !subset ) return { start, end };
    const range = previous?.subset === subset ? previous : subset;
    return { subset, start: Math.min( year, range.start ), end: Math.max( year, range.end ) };
}

export function appearsThisYear( timeline, link ) {
    return timeline.arrivals.has( link.from ) || timeline.arrivals.has( link.to );
}
