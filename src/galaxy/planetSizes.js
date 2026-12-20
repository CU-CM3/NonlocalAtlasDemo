// Keep the scale for all papers on a map. A paper with six results
// has unit radius. The area grows with the count, with less growth on
// crowded planets so the largest world still fits its orbit.
export function planetScale( planet ) {
    const count = planet.sites.length;
    return 2 * Math.sqrt( ( count + 1 ) / ( count + 22 ) );
}

export function buildingCounts( planet ) {
    const total = planet.sites.length;
    const theory = planet.sites.filter( ( s ) => s.section === 'theory' ).length;
    return { theory, numerical: total - theory, total };
}

// A filter changes which papers appear. A planet keeps every building
// on that paper. Ties retain the research area and orbit order.
export function sizeOrder( rows, key = 'total' ) {
    return rows
        .map( ( row ) => ( { ...row, ...buildingCounts( row.planet ) } ) )
        .sort( ( a, b ) => b[ key ] - a[ key ] || b.total - a.total );
}

// Give buildings enough room when we inspect a small planet up close.
export function globeSize( planet ) {
    return 0.157 + 0.138 * planetScale( planet );
}

// A diagram reserves space for its largest planet. Keep the relative
// sizes from the globe view. The number of links or highlighted sites
// never contributes to the radius.
export function relativeSizes( planets ) {
    const largest = Math.max( 0, ...planets.map( globeSize ) ) || 1;
    return ( planet ) => globeSize( planet ) / largest;
}
