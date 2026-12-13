// All positions are in the projected SVG, in CSS pixels.
function overlaps( first, second ) {
    return (
        first.left < second.right &&
        first.right > second.left &&
        first.top < second.bottom &&
        first.bottom > second.top
    );
}

export function spaceLabels(
    drawing,
    { width, height, activeId, tracedId, obstacles, measure, chosen, subgraph, zoom = 1 },
) {
    const papers = [];
    const areas = [];
    const occupied = drawing.nodes.map( ( { x, y } ) => ( {
        left: x - 12,
        right: x + 12,
        top: y - 12,
        bottom: y + 12,
    } ) );
    occupied.push( ...obstacles );

    // Include the white text outline and a small gap around each name.
    function reserve( x, y, halfWidth ) {
        const box = { left: x - halfWidth, right: x + halfWidth, top: y - 10, bottom: y + 10 };
        if ( box.left < 0 || box.right > width || box.top < 0 || box.bottom > height ) return false;
        if ( occupied.some( ( other ) => overlaps( box, other ) ) ) return false;
        occupied.push( box );
        return true;
    }

    // Reserve the selected paper's label before the other end of a traced connection.
    const targets = [ activeId, tracedId ]
        .filter( Boolean )
        .map( ( id ) => drawing.nodes.find( ( node ) => node.paper.id === id ) )
        .filter( Boolean );
    for ( const node of drawing.nodes ) {
        const include =
            subgraph ||
            chosen?.has( node.paper.id ) ||
            ( !activeId && !chosen?.size && node.paper.tier === 'core' );
        if ( include && !targets.includes( node ) ) targets.push( node );
    }
    // Use the extra room at close range for nearby papers after priority labels.
    if ( zoom >= 1.6 && !subgraph && !chosen?.size ) {
        for ( const node of drawing.nodes ) if ( !targets.includes( node ) ) targets.push( node );
    }
    for ( const node of targets ) {
        const { paper, x, y } = node;
        if ( x < 0 || x > width || y < 0 || y > height ) continue;
        const name = ( zoom >= 3 && paper.shortTitle ) || paper.mapLabel || paper.shortTitle;
        const detailed = subgraph || paper.id === activeId || paper.id === tracedId || zoom >= 2;
        const text = detailed ? `${name} · ${paper.year}` : name;
        const half = measure( text, 600 ) / 2 + 4;
        const right = Math.min( x + half + 12, width - half );
        const left = Math.max( x - half - 12, half );
        const center = Math.max( half, Math.min( x, width - half ) );
        const positions = [
            [ right, y - 7 ],
            [ left, y - 7 ],
            [ right, y + 7 ],
            [ left, y + 7 ],
        ];
        const maxGap = detailed || chosen?.size ? 126 : 46;
        for ( let gap = 26; gap <= maxGap; gap += 20 ) {
            for ( const offset of [ -gap, gap ] ) {
                positions.push( [ center, y + offset ], [ right, y + offset ], [ left, y + offset ] );
            }
        }
        const spot = positions.find( ( [ a, b ] ) => reserve( a, b, half ) );
        if ( !spot ) continue;
        const [ labelX, labelY ] = spot;
        const leader = Math.abs( labelY - y ) > 20;
        const leaderX = Math.max( labelX - half + 6, Math.min( x, labelX + half - 6 ) );
        papers.push( { node, text, x: labelX, y: labelY, leader, leaderX } );
    }

    for ( const plate of drawing.plates ) {
        if ( !plate.showName ) continue;
        const { x, y } = plate.center;
        if ( reserve( x, y, measure( plate.name, 400 ) / 2 + 4 ) ) areas.push( plate );
    }
    return { papers, areas };
}
