import { boundedCamera } from './camera.js';
import { cameraDistance, clamp, project } from './layout.js';
import { buildingCaption } from './resultLabels.js';

// Move the camera's optical center to the chosen building. Use a lower
// viewpoint for a close view, with room for its entrance and roof.
export function inspectLot( plot, layout ) {
    const { width, height } = layout;
    const d = cameraDistance( width, height );
    const tower = plot.site.building.shape === 'tower';
    const pitch = 0.665 - 0.52 * ( plot.position[ 2 ] / d );
    const pose = { x: 0, y: 0, yaw: 0, pitch, zoom: 1 };
    const target = project( plot.centerPoint, layout, pose );
    const size = Math.min( 0.226 * width, ( tower ? 0.19 : 0.224 ) * height );
    const zoom = clamp( size / ( target.scale * plot.size ), 1.04, 5 );
    const x = ( 0.5 - target.x / width ) * zoom;
    const y = ( 0.5 - target.y / height ) * zoom - 0.035;
    return { ...boundedCamera( { ...pose, zoom, x, y } ), follows: plot.key };
}

// Turn around the selected building. Keep a reader's pan and manual zoom.
export function turnDistrict( layout, plot, pose, target ) {
    target = { ...target, pitch: clamp( target.pitch, 0.34, 1.46 ) };
    if ( !plot || pose.zoom <= 1 ) return target;
    const p = project( plot.centerPoint, layout, pose );
    const q = project( plot.centerPoint, layout, target );
    return boundedCamera( {
        ...target,
        x: target.x + ( p.x - q.x ) / layout.width,
        y: target.y + ( p.y - q.y ) / layout.height,
    } );
}

function overlap( a, b ) {
    return Math.abs( a.x - b.x ) < ( a.w + b.w ) / 2 + 1 && Math.abs( a.y - b.y ) < ( a.h + b.h ) / 2 + 1;
}

function formats( pin ) {
    const formats = [];
    const full = pin.r >= 27 && buildingCaption( pin.site );
    if ( full ) formats.push( full );
    formats.push( { w: 32 + 8 * pin.key.length, h: 22 } );
    formats.push( { w: 5 + 7 * pin.key.length, h: 15, compact: true } );
    return formats;
}

// Keep labels attached to the entrances, in front of the rendered platforms.
// In a distant or oblique view, drop the number before dropping the code.
export function districtTags( layout, pins, selected, mention ) {
    const { width, height } = layout;
    const tags = {};
    const taken = pins.map( ( pin ) => {
        const hit = Math.max( 12, pin.r );
        return { key: pin.key, x: pin.x, y: pin.y, w: hit * 2, h: hit * 2 };
    } );
    const named = ( pin ) => mention && ( pin.site === mention.from || pin.site === mention.to );
    const rank = ( pin ) => ( pin.key === selected || named( pin ) ? Infinity : pin.z );
    for ( const pin of [ ...pins ].sort( ( a, b ) => rank( b ) - rank( a ) ) ) {
        const other = named( pin ) && pins.find( ( p ) => p !== pin && named( p ) );
        const above = other && other.y - pin.y > Math.abs( other.x - pin.x ) * 0.36;
        const gap = Math.min(
            ...pins.map( ( q ) => ( pin === q ? Infinity : Math.hypot( q.x - pin.x, q.y - pin.y ) ) ),
        );
        for ( const format of formats( pin ) ) {
            const { w, h } = format;
            if ( w > gap - 3 ) continue;
            const x = clamp( pin.x, w / 2 + 2, width - w / 2 - 2 );
            const bottom = Math.min(
                height - h / 2 - 2,
                pin.y + ( format.compact ? 0.43 : 0.47 ) * gap,
                pin.base.y + 0.93 * pin.r + h * 0.32,
            );
            // If the second building is below this one, leave the street
            // between them free for the arrow.
            const top = Math.max( h / 2 + 2, pin.y - Math.min( 0.47 * gap, pin.r * 1.23 + h * 0.38 ) );
            for ( const sign of above ? [ -1, 1 ] : [ 1 ] ) {
                const y = sign < 0 ? top : bottom;
                if ( sign * ( y - pin.y ) < Math.min( 12, 0.65 * pin.r ) || Math.abs( x - pin.x ) > w / 2 )
                    continue;
                const label = { ...format, x, y, dx: x - pin.x, dy: y - pin.y };
                if ( taken.some( ( b ) => b.key !== pin.key && overlap( b, label ) ) ) continue;
                tags[ pin.key ] = label;
                taken.push( label );
                break;
            }
            if ( tags[ pin.key ] ) break;
        }
        if ( named( pin ) && !tags[ pin.key ] ) {
            // At low angles the entrances line up. Try a short code on
            // the roof or to the side, still attached to this building.
            const code = formats( pin ).at( -1 );
            // A three-character ID can just miss the space between two
            // lots on a small screen. Keep the text size and trim its pad.
            if ( gap < 30 ) code.w = Math.min( code.w, 24 );
            const x = Math.max( 12, pin.r ) + code.w * 0.32;
            const y = Math.max( 12, pin.r ) + code.h * 0.32;
            for ( const [ dx, dy ] of [
                [ 0, y ],
                [ 0, -y ],
                [ -x, 0 ],
                [ x, 0 ],
                [ 0, 10 ],
                [ 0, -10 ],
            ] ) {
                const label = { ...code, x: pin.x + dx, y: pin.y + dy, dx, dy };
                if (
                    Math.min( label.x, width - label.x ) < code.w / 2 + 2 ||
                    Math.min( label.y, height - label.y ) < code.h / 2 + 2
                )
                    continue;
                if ( taken.some( ( b ) => b.key !== pin.key && overlap( b, label ) ) ) continue;
                tags[ pin.key ] = label;
                taken.push( label );
                break;
            }
        }
    }
    return tags;
}
