const cardWidth = 370;
const cardHeight = 260;
const columnGap = 128;
const rowGap = 120;
export const groupInset = 34;
const groupGap = 100;
export const groupHeaderHeight = 78;

const foundations = 'Theoretical foundations';
const discretization = 'Discretization and compatibility';
const boundaries = 'Boundaries and coupling';
const meshfree = 'Meshfree methods and peridynamics';

// Each landscape band is a column of groups. Each portrait band is a row.
const landscapeBands = [
    [ [ discretization, 2 ] ],
    [
        [ foundations, 1 ],
        [ meshfree, 1 ],
    ],
    [ [ boundaries, 2 ] ],
];
const portraitBands = [
    [ [ discretization, 3 ] ],
    [
        [ foundations, 1 ],
        [ meshfree, 2 ],
    ],
    [ [ boundaries, 3 ] ],
];

export function paperGroupName( paper ) {
    return ( typeof paper.cluster === 'string' && paper.cluster.trim() ) || 'Unassigned';
}

export function paperGroupLayout( papers, portrait = false ) {
    const byArea = new Map();
    for ( const paper of papers ) {
        const name = paperGroupName( paper );
        if ( !byArea.has( name ) ) byArea.set( name, [] );
        byArea.get( name ).push( paper );
    }
    const bands = portrait ? portraitBands : landscapeBands;
    const plannedAreas = new Set( bands.flat().map( ( [ name ] ) => name ) );
    const extraAreas = [ ...byArea.keys() ].filter( ( name ) => !plannedAreas.has( name ) ).sort();
    const extraBands = extraAreas.map( ( name ) => [
        [ name, Math.min( byArea.get( name ).length, portrait ? 3 : 2 ) ],
    ] );

    const positions = new Map();
    const groups = [];
    let bandStart = 0;
    for ( const band of [ ...bands, ...extraBands ] ) {
        let nextGroup = 0;
        let bandSize = 0;
        for ( const [ name, columns ] of band ) {
            const members = byArea.get( name );
            if ( !members ) continue;
            members.sort(
                ( a, b ) =>
                    Number( b.tier === 'core' ) - Number( a.tier === 'core' ) ||
                    a.year - b.year ||
                    a.id.localeCompare( b.id ),
            );
            const rows = Math.ceil( members.length / columns );
            const x = portrait ? nextGroup : bandStart;
            const y = portrait ? bandStart : nextGroup;
            const w = groupInset * 2 + columns * cardWidth + ( columns - 1 ) * columnGap;
            const h = groupHeaderHeight + groupInset + rows * cardHeight + ( rows - 1 ) * rowGap;
            groups.push( { name, x, y, w, h, paperIds: members.map( ( paper ) => paper.id ) } );
            members.forEach( ( paper, index ) => {
                positions.set( paper.id, {
                    x: x + groupInset + ( index % columns ) * ( cardWidth + columnGap ),
                    y: y + groupHeaderHeight + Math.floor( index / columns ) * ( cardHeight + rowGap ),
                    w: cardWidth,
                    h: cardHeight,
                } );
            } );
            nextGroup += ( portrait ? w : h ) + groupGap;
            bandSize = Math.max( bandSize, portrait ? h : w );
        }
        if ( bandSize ) bandStart += bandSize + groupGap;
    }
    return { positions, groups };
}
