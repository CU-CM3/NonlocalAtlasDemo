import { connectionGeometry, directionArrow } from './map-geometry.js';
import { groupConnections, relationTypes } from './paper-relations.js';

// Each paper maps to itself or to its outermost visible folded group.
export function groupedConnectionGeometry( connections, positions, representatives, zoom ) {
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
    const arrowZoom = Math.max( zoom, 0.2 );
    const obstacles = [ ...boxes.values() ];
    for ( const lanes of groupConnections( projected ).values() ) {
        const source = boxes.get( lanes[ 0 ].from );
        const target = boxes.get( lanes[ 0 ].to );
        // Keep even the outer lanes on the smaller frame when many papers share endpoints.
        const halfSpan = 0.4 * Math.min( source.w, source.h, target.w, target.h );
        const laneZoom = Math.max( arrowZoom, ( 7 * ( lanes.length - 1 ) ) / halfSpan );
        const geometry = connectionGeometry( lanes, boxes, laneZoom );
        for ( const { id, type } of lanes ) {
            const line = geometry.get( id );
            if ( laneZoom > arrowZoom && relationTypes[ type ].directed ) {
                line.arrow = directionArrow( line.points, arrowZoom, obstacles );
                line.arrowD = line.arrow.map( ( p, i ) => ( i ? 'L' : 'M' ) + p.x + ',' + p.y ).join( ' ' );
            }
            result.set( id, line );
        }
    }
    return result;
}
