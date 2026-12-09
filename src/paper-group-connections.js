import { connectionGeometry } from './map-geometry.js';
import { groupConnections } from './paper-relations.js';

function containsBox( frame, box ) {
    return (
        box.x >= frame.x &&
        box.y >= frame.y &&
        box.x + box.w <= frame.x + frame.w &&
        box.y + box.h <= frame.y + frame.h
    );
}

// Each paper maps to itself or to its outermost visible folded group.
export function groupedConnectionGeometry(
    connections,
    positions,
    representatives,
    zoom,
    labelBoxes = [],
    groupFrames = [],
    requestedIds = null,
) {
    const keys = new Map();
    const boxes = new Map();
    for ( const [ id, box ] of positions ) {
        // The shared router uses "|" between endpoint names. Keep its keys unambiguous.
        const key =
            typeof id === 'string'
                ? 's' + id.replaceAll( '%', '%25' ).replaceAll( '|', '%7C' )
                : String( keys.size );
        keys.set( id, key );
        boxes.set( key, box );
    }

    const projected = [];
    for ( const { id, type, from, to } of connections ) {
        const source = keys.get( representatives.get( from ) );
        const target = keys.get( representatives.get( to ) );
        if ( source !== undefined && target !== undefined && source !== target )
            projected.push( { id, type, from: source, to: target } );
    }

    const result = new Map();
    // Folded groups already serve as endpoint boxes.
    const endpointBoxes = new Set( boxes.values() );
    const openFrames = groupFrames.filter( ( frame ) => !endpointBoxes.has( frame ) );
    for ( const lanes of groupConnections( projected ).values() ) {
        // Route the complete bundle so lanes stay fixed when a filter reveals another edge.
        if ( requestedIds && !lanes.some( ( { id } ) => requestedIds.has( id ) ) ) continue;
        const source = boxes.get( lanes[ 0 ].from );
        const target = boxes.get( lanes[ 0 ].to );
        // Keep even the outer lanes on the smaller frame when many papers share endpoints.
        const halfSpan = 0.4 * Math.min( source.w, source.h, target.w, target.h );
        const laneZoom = Math.max( zoom, ( 7 * ( lanes.length - 1 ) ) / halfSpan );
        const otherFrames = openFrames.filter(
            ( frame ) => !containsBox( frame, source ) && !containsBox( frame, target ),
        );
        const geometry = connectionGeometry(
            lanes,
            boxes,
            zoom,
            [ ...labelBoxes, ...otherFrames ],
            laneZoom,
        );
        for ( const [ id, line ] of geometry ) result.set( id, line );
    }
    return result;
}
