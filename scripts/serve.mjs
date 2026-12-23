import { readFile } from 'node:fs/promises';
import { createServer as createHttpServer } from 'node:http';
import path from 'node:path';
import { pathToFileURL } from 'node:url';
import { dist, outputFiles } from './build.mjs';

const allowed = new Set( outputFiles );
const contentTypes = new Map( [
    [ '.css', 'text/css' ],
    [ '.html', 'text/html' ],
    [ '.js', 'text/javascript' ],
    [ '.mjs', 'text/javascript' ],
    [ '.json', 'application/json' ],
    [ '.svg', 'image/svg+xml' ],
    [ '.webp', 'image/webp' ],
    [ '.zip', 'application/zip' ],
] );
const contentPolicy = [
    "default-src 'self'",
    "script-src 'self'",
    "style-src 'self' 'unsafe-inline'",
    "connect-src 'self' https://api.crossref.org",
    "img-src 'self' data:",
    "object-src 'none'",
    "base-uri 'none'",
    "frame-ancestors 'none'",
].join( '; ' );

async function serveAsset( request, response ) {
    if ( request.method !== 'GET' && request.method !== 'HEAD' ) {
        response.writeHead( 405, { Allow: 'GET, HEAD' } ).end();
        return;
    }
    try {
        const url = new URL( request.url, 'http://localhost' );
        const name = decodeURIComponent( url.pathname.slice( 1 ) ) || 'index.html';
        if ( !allowed.has( name ) ) {
            response.writeHead( 404 ).end( 'Not found' );
            return;
        }
        const contents = await readFile( path.join( dist, name ) );
        const mime = contentTypes.get( path.extname( name ) ) ?? 'text/plain';
        response.writeHead( 200, {
            'Content-Type': [ 'image/webp', 'application/zip' ].includes( mime )
                ? mime
                : mime + '; charset=utf-8',
            'Content-Length': contents.byteLength,
            'Cache-Control': 'no-store',
            'X-Content-Type-Options': 'nosniff',
            'Content-Security-Policy': contentPolicy,
        } );
        response.end( request.method === 'HEAD' ? undefined : contents );
    } catch ( error ) {
        const malformed = error instanceof URIError || error.code === 'ERR_INVALID_URL';
        response.writeHead( malformed ? 400 : 404 ).end( malformed ? 'Invalid URL' : 'Not found' );
    }
}

export function createServer() {
    return createHttpServer( serveAsset );
}

if ( process.argv[ 1 ] && import.meta.url === pathToFileURL( process.argv[ 1 ] ).href ) {
    const server = createServer();
    server.on( 'error', ( error ) => {
        console.error( error.message );
        process.exitCode = 1;
    } );
    server.listen( Number( process.env.PORT || 4175 ), '127.0.0.1', () => {
        console.log( `Local: http://127.0.0.1:${server.address().port}` );
    } );
}
