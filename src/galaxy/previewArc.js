import { cameraDistance, project, rotate } from './layout.js';
import { greatCircle } from './globeRuler.js';
import { hemisphereArc } from './hemispheres.js';
import { clearOrbitPoint, orbitRoof } from './orbitMentions.js';

// A preview measures separation. Reserve arrows for actual text mentions.
// The far-side control uses the same projection as the two-hemisphere chart.
export function previewArc( layout, pose, pair, pins, tags, arrows, compass ) {
    const sites = [ pair.a, pair.b ].map( ( site ) => layout.sites.find( ( p ) => p.site === site ) );
    if ( sites.some( ( p ) => !p ) ) return;
    if ( arrows.some( ( a ) => pair.direct.includes( a.mention ) ) ) return;
    const rotated = sites.map( ( p ) => ( { key: p.key, normal: rotate( p.normal, pose ) } ) );
    const back = rotated.filter( ( p ) => p.normal[ 2 ] < 0 );
    const far = compass && back.length ? hemisphereArc( ...rotated ).get( -1 )?.path : null;
    if ( back.length === 2 ) return { far };

    // Stop the line at the horizon. Keep roofs, captions, the compass and
    // the gold passage markers clear, including while the reader zooms in.
    const { angle, at } = greatCircle( { sites } );
    const { width, height } = layout;
    const radius = layout.bodies[ 0 ].radius;
    const range = cameraDistance( width, height );
    const lift = radius + Math.min( sites[ 0 ].size, sites[ 1 ].size ) * 0.16;
    const horizon = Math.max(
        0,
        lift * Math.cos( Math.acos( radius / range ) + Math.acos( radius / lift ) ),
    );
    const disks = pins.flatMap( ( p ) => orbitRoof( p, layout, pose ) );
    for ( const a of arrows ) disks.push( { ...a.marker, r: 13 } );
    const boxes = Object.values( tags );
    if ( compass ) boxes.push( compass );
    const steps = Math.max( 24, Math.ceil( ( angle * lift * pose.zoom ) / 2 ) );
    const samples = [];
    let path = '',
        start;
    for ( let i = 0; i <= steps; i++ ) {
        const point = at( ( angle * i ) / steps ).map( ( v ) => v * lift );
        const p = project( point, layout, pose );
        if (
            p.z < horizon ||
            Math.min( p.x, width - p.x, p.y, height - p.y ) < 0 ||
            !clearOrbitPoint( p, 3, disks, boxes )
        ) {
            start = undefined;
            continue;
        }
        const xy = p.x.toFixed( 1 ) + ',' + p.y.toFixed( 1 );
        samples.push( p );
        if ( start == null ) start = 'M' + xy;
        else {
            path += start + 'L' + xy;
            start = '';
        }
    }
    // A short list suffices to keep the preview away from the visible arc.
    const step = Math.max( 1, Math.ceil( samples.length / 6 ) );
    const obstacles = samples.filter( ( _, i ) => !( i % step ) ).map( ( p ) => ( { ...p, r: 4 } ) );
    return { path, far, obstacles };
}
