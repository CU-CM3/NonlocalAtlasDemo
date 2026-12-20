import { fits } from './annotations.js';
import { arc } from './curves.js';
import { lanes } from './atlas.js';
import { mentionStyle, recordKey } from './resultPaths.js';

const distance = ( a, b ) => Math.hypot( a.x - b.x, a.y - b.y );
const foot = ( p ) => Math.max( 12, p.r * 1.005 );

// Group all records between the same two worlds. A reading path can go
// out to another planet and come back to a different plot on this planet.
function lanesByWorld( path, pins, span ) {
    const groups = new Map();
    for ( const [ i, step ] of path.steps.entries() ) {
        const from = pins.get( step.from.key ),
            to = pins.get( step.to.key );
        if ( !from || !to || from.planet === to.planet ) continue;
        const [ a, b ] = from.planet.id < to.planet.id ? [ from, to ] : [ to, from ];
        const key = a.planet.id + '/' + b.planet.id;
        if ( !groups.has( key ) ) groups.set( key, [] );
        step.records.forEach( ( record, j ) => {
            groups
                .get( key )
                .push( { key: recordKey( i, j ), a, b, sign: record.from === a.key ? 1 : -1 } );
        } );
    }
    const bends = new Map();
    for ( const rows of groups.values() ) {
        if ( rows.length < 2 ) continue;
        const { a, b } = rows[ 0 ];
        const rank = ( row ) => ( row.a.y + row.b.y ) * ( b.x - a.x ) - ( row.a.x + row.b.x ) * ( b.y - a.y );
        rows.sort( ( u, v ) => rank( u ) - rank( v ) );
        const length = Math.min( ...rows.map( ( row ) => distance( row.a, row.b ) ) );
        const limit = span * ( rows.length > 2 ? 0.155 : 0.31 );
        const gap = Math.max( 22, Math.min( limit, 160, length * ( rows.length > 2 ? 0.24 : 0.36 ) ) );
        rows.forEach( ( row, i ) => bends.set( row.key, row.sign * ( i - ( rows.length - 1 ) / 2 ) * gap ) );
    }
    return bends;
}

// On a folded path, bow a single passage away from the nearest other
// building on this planet. This separates the arrows at a tight turn.
function curveSide( first, last, pins ) {
    const middle = { x: ( first.x + last.x ) / 2, y: ( first.y + last.y ) / 2 };
    let closest = Infinity;
    let side = 1;
    for ( const p of pins ) {
        if ( p === first || p === last || p.planet !== first.planet ) continue;
        const gap = distance( p, middle );
        if ( gap >= closest ) continue;
        closest = gap;
        const dx = last.x - first.x,
            dy = last.y - first.y;
        side = dx * ( p.y - first.y ) > dy * ( p.x - first.x ) ? -1 : 1;
    }
    return side;
}

// A reciprocal mention has two independent sources. Split them into two
// curves and orient each one by its passage, even on a reverse reading.
function connectors( path, pins, layout ) {
    const byKey = new Map( pins.map( ( p ) => [ p.key, p ] ) );
    const offsets = lanesByWorld( path, byKey, Math.min( layout.width, layout.height ) );
    const lines = [];
    for ( const [ i, step ] of path.steps.entries() ) {
        const first = byKey.get( step.from.key ),
            last = byKey.get( step.to.key );
        if ( !first || !last ) continue;
        const span = distance( first, last );
        if ( span < foot( first ) + foot( last ) + 1 ) continue;
        const split = step.records.length > 1;
        const space = span - foot( first ) - foot( last );
        const bend = split
            ? Math.max( 12.5, Math.min( 95, span * 0.205 ) )
            : Math.max( Math.min( 64, span * 0.1 ), 18 - space );
        const side = split || first.planet !== last.planet ? 1 : curveSide( first, last, pins );
        const clip = ( p ) => ( { ...p, r: Math.max( 2, foot( p ) - 5 ) } );
        for ( const [ j, record ] of step.records.entries() ) {
            const reverse = record.from !== first.key;
            const a = reverse ? last : first,
                b = reverse ? first : last;
            const offset =
                offsets.get( recordKey( i, j ) ) ?? ( j % 2 ? -1 : side ) * ( reverse ? -1 : 1 ) * bend;
            const curve = arc( clip( a ), clip( b ), offset, true, true );
            const center = curve.sample( 0.5 );
            const u = curve.sample( 0.49 ),
                v = curve.sample( 0.51 );
            const angle = ( Math.atan2( v.y - u.y, v.x - u.x ) * 180 ) / Math.PI;
            const scale = Math.min( 1, Math.max( 0.62, ( space + 6 ) / 34 ) );
            lines.push( {
                key: recordKey( i, j ),
                record,
                a,
                b,
                ...curve,
                center,
                scale,
                angle,
                ...( record.mention ? mentionStyle : lanes[ record.link.type ] ),
            } );
        }
    }
    return lines;
}

function offsets( pin, w, h, gap ) {
    const r = foot( pin ) + gap;
    const x = r + w / 2,
        y = r + h / 2;
    const a = r * 0.72 + w / 2,
        b = r * 0.72 + h / 2;
    return [
        [ 0, y ],
        [ 0, -y ],
        [ x, 0 ],
        [ -x, 0 ],
        [ a, b ],
        [ -a, b ],
        [ a, -b ],
        [ -a, -b ],
        [ x, h * 0.5 ],
        [ x, -h * 0.5 ],
        [ -x, h * 0.5 ],
        [ -x, -h * 0.5 ],
        [ w * 0.4, y ],
        [ -w * 0.4, y ],
        [ w * 0.4, -y ],
        [ -w * 0.4, -y ],
        [ 0, y + 5 ],
        [ 0, -y - 5 ],
    ];
}

function buildingTags( layout, pin, occupied, pins ) {
    const list = [];
    const n = pin.site.code.length;
    for ( const compact of [ false, true ] ) {
        const w = compact ? n * 7 + 7 : n * 8 + 26;
        const h = compact ? 15 : 23;
        for ( const [ dx, dy ] of offsets( pin, w, h, compact ? 1.1 : 4 ) ) {
            const box = { x: pin.x + dx, y: pin.y + dy, w, h };
            if ( pins.some( ( p ) => p !== pin && distance( box, p ) + 1 < distance( box, pin ) ) ) continue;
            if ( fits( box, layout, occupied ) ) list.push( { ...box, dx, dy, compact, pin } );
        }
    }
    return list;
}

function worldTags( layout, body, occupied, bodies ) {
    const list = [];
    const { planet, x, y, r } = body;
    const side = x < layout.width / 2 ? -1 : 1;
    const above = y < layout.height / 2 ? -1 : 1;
    for ( const compact of [ false, true ] ) {
        const name = compact ? planet.id : planet.id + ' · ' + planet.name;
        const w = compact ? 32 : 20 + name.length * 7.9;
        const h = compact ? 24 : 28;
        if ( !compact && ( w > r * 2.5 || layout.height < 350 ) ) continue;
        const vertical = r + h / 2 + 7;
        const horizontal = r + w / 2 + 7;
        for ( const [ dx, dy ] of [
            [ 0, above * vertical ],
            [ 0, -above * vertical ],
            [ horizontal * side, 0 ],
            [ -horizontal * side, 0 ],
            [ side * ( 0.72 * r + w / 2 ), above * ( 0.72 * r + h / 2 ) ],
            [ side * ( 0.72 * r + w / 2 ), -above * ( 0.72 * r + h / 2 ) ],
            [ -side * ( 0.72 * r + w / 2 ), above * ( 0.72 * r + h / 2 ) ],
            [ -side * ( 0.72 * r + w / 2 ), -above * ( 0.72 * r + h / 2 ) ],
            ...[ -1, 1 ].flatMap( ( sign ) => [
                [ r * 0.42 * sign, above * vertical ],
                [ r * 0.42 * sign, -above * vertical ],
                [ side * horizontal, r * 0.42 * sign ],
                [ -side * horizontal, r * 0.42 * sign ],
            ] ),
            [ 0, above * ( vertical + 18 ) ],
            [ 0, -above * ( vertical + 18 ) ],
            [ side * ( horizontal + 16 ), 0 ],
            [ -side * ( horizontal + 16 ), 0 ],
        ] ) {
            const box = { x: x + dx, y: y + dy, w, h };
            if ( compact ) {
                box.x = Math.max( 5 + w / 2, Math.min( box.x, layout.width - 5 - w / 2 ) );
                box.y = Math.max( 5 + h / 2, Math.min( box.y, layout.height - 5 - h / 2 ) );
            }
            const gap = distance( box, body ) - body.r;
            if ( gap < -body.r * 0.28 ) continue;
            if ( bodies.some( ( p ) => p !== body && distance( box, p ) - p.r < gap + 2 ) ) continue;
            if ( fits( box, layout, occupied ) ) list.push( { ...box, body, compact, name } );
        }
    }
    return list;
}

// Give a crowded building first choice. An alternate position for an
// earlier label can make room for a later label on a small planet.
function place( layout, candidates ) {
    const rows = candidates.filter( ( row ) => row.length ).sort( ( a, b ) => a.length - b.length );
    const labels = [];
    let budget = 80,
        best = [];
    function search( i ) {
        if ( labels.length > best.length ) best = labels.slice();
        if ( labels.length + rows.length - i <= best.length || !budget ) return;
        budget--;
        let placed = false;
        for ( const box of rows[ i ] ) {
            if ( !fits( box, layout, labels ) ) continue;
            placed = true;
            labels.push( box );
            search( i + 1 );
            if ( !budget || best.length === rows.length ) return;
            labels.pop();
        }
        if ( !placed ) search( i + 1 );
    }
    search( 0 );
    return best;
}

export function pathLabels( layout, path, bodies, pins ) {
    const lines = connectors( path, pins, layout );
    const occupied = pins.map( ( p ) => ( { x: p.x, y: p.y, r: foot( p ) + 0.72 } ) );
    for ( const line of lines ) {
        const count = Math.ceil( distance( line.a, line.b ) / 6 );
        occupied.push( { ...line.center, r: 8 * line.scale + 1 } );
        for ( let n = 0; n <= count; n++ ) occupied.push( { ...line.sample( n / count ), r: 3 } );
    }
    const choices = [
        ...pins.map( ( p ) => buildingTags( layout, p, occupied, pins ) ),
        ...bodies.map( ( body ) =>
            worldTags( layout, body, [ ...occupied, ...bodies.filter( ( p ) => p !== body ) ], bodies ),
        ),
    ];
    const tags = {},
        titles = [];
    for ( const box of place( layout, choices ) ) {
        if ( box.body ) titles.push( box );
        else tags[ box.pin.key ] = box;
    }
    return { lines, tags, titles };
}
