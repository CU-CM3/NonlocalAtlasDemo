import { previewDistance } from './distances.js';
import { distancePath } from './location.js';

// The two controls for the same building (globe and list) must open the
// exact pair in its preview. A manually chosen pair can span both sides
// of the globe, even when a filter dims one or both buildings.
export function measureTool( { planet, site, landed }, highlight, pending ) {
    if ( landed || planet.sites.length < 2 ) return;
    const from = pending?.from || site;
    const targets = highlight.active ? highlight.results : undefined;
    const readings = new Map();
    for ( const row of planet.sites ) {
        const preview = previewDistance( planet, row, from, targets );
        if ( preview ) readings.set( row, preview );
    }
    const instruction = from
        ? 'Select a second building to measure from ' + from.code
        : 'Select two buildings to measure their distance';
    return { planet, active: !!pending, from, readings, instruction };
}

// The list can retain focus while the visual preview moves between
// hemispheres. Give its buttons the same reading without an SVG dependency.
export function measureDescription( tool, site ) {
    if ( !tool ) return;
    if ( tool.active && site === tool.from ) return 'Start of measurement. Select again to cancel.';
    const row = tool.readings.get( site );
    if ( !row ) return tool.active ? tool.instruction : undefined;
    const label = row.filtered ? 'Nearest match' : row.nearest ? 'Nearest' : 'Distance to';
    return label + ' ' + row.site.code + ' · ' + row.pair.angle.toFixed( 1 ) + '° · ' + row.reason;
}

// Some browsers drop the Shift modifier on a keyboard-generated click.
// Handle Shift + Enter here and let ordinary activation open the result.
export function measureClick( tool, site, event, emit ) {
    if ( !tool ) return false;
    const quick =
        event.shiftKey &&
        !event.altKey &&
        !event.ctrlKey &&
        !event.metaKey &&
        tool.readings.get( site );
    if ( !tool.active && !quick ) return false;
    if ( event.type === 'keydown' ) {
        event.preventDefault();
        if ( event.repeat ) return true;
    }
    const { from, planet } = tool;
    if ( from && from !== site ) emit( 'visit', distancePath( planet, from, site ) );
    else if ( quick ) emit( 'visit', distancePath( planet, site, quick.site ) );
    else emit( 'mark', from ? null : { from: site } );
    return true;
}
