export function focusCell( button ) {
    if ( !button ) return;
    button.focus( { preventScroll: true } );
    button.scrollIntoView( { block: 'nearest', inline: 'nearest' } );
}

// A table knows its column count. A responsive list can change its
// number of columns when a dialog or a browser window changes size.
export function moveInGrid( event, columns ) {
    if ( event.ctrlKey || event.metaKey || event.shiftKey || event.altKey ) return;
    if ( !event.key.startsWith( 'Arrow' ) && event.key !== 'Home' && event.key !== 'End' ) return;
    const items = [ ...event.currentTarget.querySelectorAll( 'button' ) ];
    const index = items.indexOf( event.target );
    if ( index < 0 ) return;
    const step = columns ?? items.filter( ( b ) => b.offsetTop === items[ 0 ].offsetTop ).length;
    const next = {
        Home: 0,
        End: items.length - 1,
        ArrowLeft: index - 1,
        ArrowRight: index + 1,
        ArrowUp: index - step,
        ArrowDown: index + step,
    }[ event.key ];
    if ( !Number.isInteger( next ) ) return;
    event.preventDefault();
    focusCell( items[ next ] );
}
