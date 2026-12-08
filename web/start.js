import( './app.js' )
    .then( ( { start } ) => start() )
    .catch( ( error ) => {
        document.getElementById( 'reading-panel' ).replaceChildren();
        const alert = document.getElementById( 'error' );
        alert.hidden = false;
        alert.textContent =
            location.protocol === 'file:'
                ? 'Open the atlas through a web server. Run npm start in the project folder. Open the local address it prints.'
                : 'The atlas could not start. Reload the page. For a local preview, restart the server with npm start.';
        console.error( error );
    } );
