export function restoreLocation( openRecord ) {
    let hash;
    try {
        hash = decodeURIComponent( location.hash.slice( 1 ) );
    } catch {
        return;
    }
    const [ id, layer ] = hash.split( '/' );
    const targetLayer = [ '0', '1', '2' ].includes( layer )
        ? Number( layer )
        : id.endsWith( '-evidence' )
          ? 2
          : 1;
    openRecord( id, targetLayer );
}
