function curve( start, control, end, split ) {
    let path = `M${start.x} ${start.y} Q${control.x} ${control.y} ${end.x} ${end.y}`;
    function sample( t ) {
        const mix = ( key ) =>
            ( 1 - t ) ** 2 * start[ key ] + 2 * ( 1 - t ) * t * control[ key ] + t ** 2 * end[ key ];
        return { x: mix( 'x' ), y: mix( 'y' ) };
    }
    // Divide the same quadratic into two pieces. SVG can now orient a single
    // arrow on the curve, well away from the tightly packed inner endpoints.
    if ( split ) {
        const t = split === true ? 0.5 : split;
        const mid = sample( t );
        const part = ( p, u ) =>
            p.x * ( 1 - u ) + control.x * u + ' ' + ( p.y * ( 1 - u ) + control.y * u );
        path = `M${start.x} ${start.y} Q${part( start, t )} ${mid.x} ${mid.y} Q${part( end, 1 - t )} ${end.x} ${end.y}`;
    }
    return { path, sample };
}

export function arc( a, b, bend, directed = false, middle = false ) {
    const dx = b.x - a.x,
        dy = b.y - a.y;
    const length = Math.max( 1, Math.hypot( dx, dy ) );
    // On a neighbor map the central planet can be several times larger than
    // the other endpoint. Put the control point between the visible limbs.
    const offset = middle ? ( a.r - b.r ) / ( 2 * length ) : 0;
    const control = {
        x: ( a.x + b.x ) / 2 + dx * offset - ( dy * bend ) / length,
        y: ( a.y + b.y ) / 2 + dy * offset + ( dx * bend ) / length,
    };
    // Clip both ends to the limb. Leave the entire arrowhead outside the target.
    function edge( body, extra ) {
        const gap = body.r + extra;
        const ratio = gap / Math.max( gap, Math.hypot( body.x - control.x, body.y - control.y ) );
        return {
            x: body.x + ratio * ( control.x - body.x ),
            y: body.y + ratio * ( control.y - body.y ),
        };
    }
    return curve( edge( a, 4 ), control, edge( b, directed && !middle ? 8 : 4 ), directed && middle );
}

// Leave each bank facing the other star. Start to fan the routes apart
// before they turn across the gap. The orbit stays clear of long diagonals.
export function crossing( a, b, axis, bend, arrow ) {
    const dx = b.x - a.x,
        dy = b.y - a.y;
    const along = axis.x * dx + axis.y * dy;
    const across = axis.x * dy - axis.y * dx;
    const reach = along * 0.43;
    const fan = Math.sign( across ) * Math.min( Math.abs( across ) * 0.14, Math.abs( along ) * 0.18 );
    function point( p, u, v ) {
        return { x: p.x + axis.x * u - axis.y * v, y: p.y + axis.y * u + axis.x * v };
    }
    // Separate parallel records across their chord, even when that chord
    // is nearly parallel to the bank on a narrow screen.
    const slope = Math.sign( along ) / Math.max( 1, Math.hypot( along, across ) );
    const shift = -across * slope * bend;
    const limit = Math.abs( reach ) * 0.78;
    const pull = Math.max( -limit, Math.min( limit, shift ) );
    const side = along * slope * bend;
    const controlA = point( a, reach + pull, side + fan );
    const controlB = point( b, -reach + pull, side - fan );
    function edge( body, control ) {
        const distance = Math.hypot( body.x - control.x, body.y - control.y );
        return mix( body, control, Math.min( 0.85, ( body.r + 3 ) / ( distance || 1 ) ) );
    }
    const start = edge( a, controlA );
    const end = edge( b, controlB );
    function mix( p, q, t ) {
        return { x: p.x + ( q.x - p.x ) * t, y: p.y + ( q.y - p.y ) * t };
    }
    function split( t ) {
        const p = mix( start, controlA, t );
        const q = mix( controlA, controlB, t );
        const r = mix( controlB, end, t );
        const left = mix( p, q, t );
        const right = mix( q, r, t );
        return { p, left, mid: mix( left, right, t ), right, r };
    }
    const xy = ( p ) => p.x + ' ' + p.y;
    const segment = ( a, b, c ) => ' C' + xy( a ) + ' ' + xy( b ) + ' ' + xy( c );
    let path = 'M' + xy( start );
    if ( arrow ) {
        const { p, left, mid, right, r } = split( arrow );
        path += segment( p, left, mid ) + segment( right, r, end );
    } else path += segment( controlA, controlB, end );
    return { path, sample: ( t ) => split( t ).mid };
}
