export const requestedAddress = Symbol( 'requested galaxy address' );

// WebKit rejected a burst of 100 history writes in 10 seconds. A single
// visit can save the previous camera and push a new address. Allow short
// bursts, then combine repeated input into the latest requested visit.
// Schedule both writes together so Back never sees a half-finished visit.
export function historyWriter( host = window ) {
    const interval = 170;
    const burst = 32 * interval;
    let through = 0;
    let timer, pending;
    function cancel() {
        if ( timer === undefined ) return false;
        host.clearTimeout( timer );
        timer = undefined;
        pending = undefined;
        return true;
    }
    function write( cost, visit, href ) {
        cancel();
        const now = host.performance.now();
        const end = Math.max( now, through ) + cost * interval;
        function commit() {
            through = end;
            timer = undefined;
            pending = undefined;
            visit();
        }
        const delay = end - burst - now;
        if ( delay <= 0 ) commit();
        else {
            pending = href;
            timer = host.setTimeout( commit, Math.ceil( delay ) );
        }
    }
    return { write, cancel, pending: () => pending };
}

function yearAreas( parts ) {
    const limited = parts[ 1 ] === 'author' || parts[ 1 ] === 'topic';
    return parts.slice( limited ? 4 : 2 ).join( '/' );
}

// A tab can keep the route to its own previous view. Shared addresses stand alone.
// Store one address and a distance instead of a copy of the entire history.
export function galaxyTravel( current, target, back, fromScene = false, flight ) {
    if ( !current || !target ) return {};
    const [ , level, ...to ] = target.split( '/' );
    // A shared flight can omit its endpoints. Use the resolved itinerary
    // to recognize the next step, but keep the original address for Back.
    const [ , previous, ...from ] = ( flight || current ).split( '/' );
    const same = level === previous;
    const entry = { href: current, depth: 1 };
    const continued = back && { ...back, depth: back.depth + 1 };

    // Pins and link filters change the overview in place. Opening a record
    // still creates a separate visit so Back can restore the pair.
    if ( ( level === 'pin' && ( same || !previous ) ) || ( !level && previous === 'pin' ) )
        return { replace: true };

    if ( level === 'year' ) {
        if ( same && yearAreas( to ) === yearAreas( from ) ) return { replace: true };
        if ( same && continued ) return { back: continued };
        if ( !same && ( to[ 1 ] === 'author' || to[ 1 ] === 'topic' ) ) return { back: entry };
        return {};
    }

    if ( level === 'fly' ) {
        if ( same && from[ 0 ] === 'plan' && to[ 0 ] === 'plan' ) {
            if ( from.slice( 2 ).join( '/' ) === to.slice( 2 ).join( '/' ) ) return { replace: true };
            return { back: entry };
        }
        if ( same && from[ 0 ] === to[ 0 ] && from[ 1 ] === to[ 1 ] ) return { replace: true };
        return { back: entry };
    }
    if ( level === 'plan' ) {
        // A shared flight can open its plan. Escape must not loop back to the flight.
        if ( previous === 'fly' && from[ 0 ] === 'plan' && from.slice( 2 ).join( '/' ) === to.join( '/' ) )
            return {};
        return same ? { replace: true } : { back: entry };
    }
    if ( [ 'saved', 'mentions', 'distance', 'topics', 'result-path', 'maps' ].includes( level ) )
        return same ? { replace: true } : { back: entry };
    // A link filter changes the current pair of systems in place. Opening
    // either star must leave the same filtered map available on return.
    if ( previous === 'between' ) {
        if ( level === 'system' && from.slice( 0, 2 ).includes( to[ 0 ] ) ) return { back: entry };
        if ( same && to[ 0 ] === from[ 0 ] && to[ 1 ] === from[ 1 ] ) return { replace: true };
    }
    if ( level === 'citations' ) {
        if ( same && from[ 0 ] === to[ 0 ] && from[ 1 ] === to[ 1 ] ) return { replace: true };
        return { back: entry };
    }
    if ( level === 'linked' ) {
        // Switching the partner leaves the same result in the center. Moving
        // to a new result is a step that browser Back can retrace.
        if ( same && from.slice( 0, 3 ).join( '/' ) === to.slice( 0, 3 ).join( '/' ) )
            return { replace: true };
        return { back: same ? continued : entry };
    }
    // A shared link to two citations leads up to the corresponding comparison.
    if ( previous === 'citations' && level === 'compare' && from[ 0 ] === to[ 0 ] && from[ 1 ] === to[ 1 ] )
        return {};

    if ( level === 'paper' || level === 'land' ) {
        if ( previous === 'mentions' || previous === 'distance' )
            return to.length > 1 ? { back: { ...entry, direct: true } } : {};
        // A planet or its ID can open directly from the overview. Returning
        // there preserves the camera. A search starts a new visit to the system.
        if ( fromScene && !previous ) return { back: { ...entry, direct: false } };
        // A result check can lead straight to a building. After the reader
        // returns to its surface, the next step leads back to the original list.
        if ( ( previous === 'paper' || previous === 'land' ) && from[ 0 ] === to[ 0 ] && back )
            return { back: { ...continued, direct: back.direct && to.length > 1 } };
        if ( previous === 'links' && from[ 0 ] === to[ 0 ] ) return {};
        if (
            [
                'checks',
                'topics',
                'result-path',
                'saved',
                'year',
                'link',
                'linked',
                'links',
                'pin',
                'path',
                'plan',
                'fly',
                'maps',
                'between',
                'compare',
                'citations',
            ].includes( previous )
        )
            return { back: { ...entry, direct: to.length > 1 } };
    }
    if ( level === 'stop' ) {
        if ( previous === 'path' ) return { back: entry };
        if ( same && to.slice( 0, 4 ).join( '/' ) === from.slice( 0, 4 ).join( '/' ) )
            return { back: continued };
    }
    // A shared stop leads back to its complete path. Avoid a cycle on Escape.
    if (
        level === 'path' &&
        ( previous === 'stop' || previous === 'fly' ) &&
        to[ 0 ] === from[ 0 ] &&
        to[ 1 ] === from[ 1 ]
    )
        return {};
    if ( [ 'path', 'link', 'between', 'links', 'compare' ].includes( level ) ) {
        const retain = same && ( level !== 'links' || to[ 0 ] === from[ 0 ] );
        return { back: retain && continued ? continued : entry };
    }
    return {};
}
