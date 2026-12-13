export function yearAxisTicks( first, last, length, activeYear ) {
    if ( !Number.isSafeInteger( first ) || !Number.isSafeInteger( last ) || first > last ) return [];
    if ( first === last ) return [ first ];
    const span = last - first;
    const gap = Number.isFinite( length ) && length > 0 ? ( span * 22 ) / length : Infinity;
    const priority = [];
    const fits = ( year ) => priority.every( ( label ) => Math.abs( label - year ) >= gap );
    for ( const year of [ activeYear, first, last ] ) {
        if ( Number.isSafeInteger( year ) && year >= first && year <= last && fits( year ) )
            priority.push( year );
    }
    if ( gap > span ) return priority;

    // Jump between round years, even when the axis spans many centuries.
    const target = Math.max( 1, gap, span / 100 );
    const magnitude = 10 ** Math.floor( Math.log10( target ) );
    const step = magnitude * [ 1, 2, 5, 10 ].find( ( n ) => magnitude * n >= target );
    const ticks = [ ...priority ];
    for ( let year = Math.ceil( first / step ) * step; year < last; year += step ) {
        if ( fits( year ) ) ticks.push( year );
    }
    return ticks.sort( ( a, b ) => a - b );
}
