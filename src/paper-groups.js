// Layout units are independent of the camera. Even grid spans keep dot centers on the grid.
export const mapGrid = 10;
const cardWidth = 380;
const cardHeight = 260;
const columnGap = 120;
const rowGap = 120;
export const groupInset = 40;
export const groupHeaderHeight = 80;

// Pack small groups into the same column (landscape) or row (portrait).
function layoutBands( byArea, portrait, maxSpan, compact ) {
    const bands = [];
    for ( const [ name, members ] of byArea ) {
        let columns = Math.ceil( Math.sqrt( members.length / ( portrait ? 1 : 2 ) ) );
        if ( compact ) {
            columns = portrait
                ? Math.min( members.length, maxSpan )
                : Math.ceil( members.length / maxSpan );
        }
        const span = portrait ? columns : Math.ceil( members.length / columns );
        let band = bands.find( ( entry ) => entry.span + span <= maxSpan );
        if ( !band ) {
            band = { span: 0, areas: [] };
            bands.push( band );
        }
        band.span += span;
        band.areas.push( [ name, columns ] );
    }
    return bands;
}

export function paperGroupName( paper ) {
    return ( typeof paper.cluster === 'string' && paper.cluster.trim() ) || 'Unassigned';
}

// Preserve each area's color when the map is filtered or rotated.
export function paperGroupTones( papers ) {
    const palette = [ 'sage', 'blue', 'clay', 'violet', 'gold' ];
    const names = new Set( papers.map( paperGroupName ) );
    return new Map( Array.from( names, ( name, i ) => [ name, palette[ i % palette.length ] ] ) );
}

export function paperGroupLayout( papers, portrait = false, compactSpan ) {
    // Leave room for the connection counts at the smaller portrait fit scale.
    const groupGap = compactSpan ? 160 : portrait ? 340 : 250;
    const byArea = new Map();
    for ( const paper of papers ) {
        const name = paperGroupName( paper );
        if ( !byArea.has( name ) ) byArea.set( name, [] );
        byArea.get( name ).push( paper );
    }
    const positions = new Map();
    const groups = [];
    let bandStart = 0;
    const maxSpan =
        compactSpan ?? ( portrait ? 3 : Math.max( 3, Math.ceil( Math.sqrt( papers.length / 2 ) ) ) );
    for ( const band of layoutBands( byArea, portrait, maxSpan, !!compactSpan ) ) {
        let nextGroup = 0;
        let bandSize = 0;
        for ( const [ name, columns ] of band.areas ) {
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
