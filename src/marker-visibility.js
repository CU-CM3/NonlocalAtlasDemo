function clamp( value, min, max ) {
    return Math.max( min, Math.min( value, max ) );
}

function freeRegions( width, height, panel ) {
    if ( !panel ) return [ { x: 0, y: 0, w: width, h: height } ];
    const bottom = clamp( panel.bottom, 0, height );
    const right = clamp( panel.right, 0, width );
    return [
        { x: 0, y: 0, w: clamp( panel.left, 0, width ), h: height },
        { x: 0, y: 0, w: width, h: clamp( panel.top, 0, height ) },
        { x: 0, y: bottom, w: width, h: height - bottom },
        { x: right, y: 0, w: width - right, h: height },
    ];
}

// Try each side of the marker without obscuring the open paper or moving the camera.
export function previewBounds( point, nodes, width, height, box, panel, keepClear = [] ) {
    const inset = 10;
    const gap = 20;
    const { x, y } = point;
    const w = box.width;
    const spots = [];
    for ( const area of freeRegions( width, height, panel ) ) {
        const left = area.x + inset;
        const right = area.x + area.w - inset - w;
        if ( right < left ) continue;
        const top = area.y + inset;
        const bottom = area.y + area.h - inset;
        const center = clamp( x - w / 2, left, right );
        if ( x + gap <= right ) spots.push( [ Math.max( left, x + gap ), top, bottom ] );
        if ( x - gap - w >= left ) spots.push( [ Math.min( right, x - gap - w ), top, bottom ] );
        spots.push( [ center, Math.max( top, y + gap ), bottom ] );
        spots.push( [ center, top, Math.min( bottom, y - gap ) ] );
    }
    // Size the content from the available space, independent of its current line wrapping.
    const maxHeight = Math.floor( Math.max( ...spots.map( ( [ , top, bottom ] ) => bottom - top ) ) );
    if ( maxHeight <= 0 ) return;
    const h = Math.min( box.height, maxHeight );
    const candidates = [];
    for ( const [ left, min, max ] of spots ) {
        if ( max - min < h ) continue;
        const top = clamp( y - h / 2, min, max - h );
        const right = left + w;
        const bottom = top + h;
        const covers = ( p ) =>
            p.x > left - 12 && p.x < right + 12 && p.y > top - 12 && p.y < bottom + 12;
        const distance = Math.hypot( x - clamp( x, left, right ), y - clamp( y, top, bottom ) );
        candidates.push( {
            bounds: { left, top, right, bottom, maxHeight },
            endpoints: keepClear.filter( covers ).length,
            detached: distance > gap + 1,
            covered: nodes.filter( covers ).length,
            distance,
        } );
    }
    // Preserve both ends of a trace, then prefer a card next to its marker.
    candidates.sort(
        ( a, b ) =>
            a.endpoints - b.endpoints ||
            a.detached - b.detached ||
            a.covered - b.covered ||
            a.distance - b.distance,
    );
    return candidates[ 0 ]?.bounds;
}

// Choose a rectangle clear of the inspector, so the entire line stays visible.
export function connectionFrame( from, to, width, height, panel, zoom ) {
    const dx = Math.abs( to.x - from.x );
    const dy = Math.abs( to.y - from.y );
    let best;
    for ( const { x, y, w, h } of freeRegions( width, height, panel ) ) {
        if ( w <= 32 || h <= 32 ) continue;
        const spaceX = w - 2 * clamp( w * 0.14, 16, 100 );
        const spaceY = h - 2 * clamp( h * 0.14, 16, 80 );
        const scale = Math.min( 4 / zoom, spaceX / dx, spaceY / dy );
        const area = w * h;
        if ( !best || scale > best.scale || ( scale === best.scale && area > best.area ) )
            best = { x: x + w / 2, y: y + h / 2, scale, area };
    }
    return best;
}

// Coordinates are CSS pixels. Reserve enough space for the full marker hit area.
export function visibleMarkerPosition( point, viewport, panel, margin = 16 ) {
    const insetX = Math.min( margin, ( viewport.right - viewport.left ) / 2 );
    const insetY = Math.min( margin, ( viewport.bottom - viewport.top ) / 2 );
    const left = viewport.left + insetX;
    const right = viewport.right - insetX;
    const top = viewport.top + insetY;
    const bottom = viewport.bottom - insetY;
    const x = clamp( point.x, left, right );
    const y = clamp( point.y, top, bottom );
    const inside = { x, y };
    if ( !panel ) return inside;

    const before = panel.left - margin;
    const after = panel.right + margin;
    const above = panel.top - margin;
    const below = panel.bottom + margin;
    if ( x <= before || x >= after || y <= above || y >= below ) return inside;

    const candidates = [];
    if ( before >= left ) candidates.push( { x: before, y } );
    if ( after <= right ) candidates.push( { x: after, y } );
    if ( above >= top ) candidates.push( { x, y: above } );
    if ( below <= bottom ) candidates.push( { x, y: below } );
    // Measure from the original point, which can be outside the viewport after a resize.
    const distance = ( candidate ) => Math.hypot( point.x - candidate.x, point.y - candidate.y );
    return candidates.sort( ( a, b ) => distance( a ) - distance( b ) )[ 0 ] ?? inside;
}
