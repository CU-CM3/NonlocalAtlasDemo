// Run with lake env node check.mjs in lean/. Only --record writes audit.json.
import { execFileSync } from 'node:child_process';
import { mkdir, readFile, writeFile } from 'node:fs/promises';
import { delimiter, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import assert from 'node:assert/strict';
import { readModule, allModules as papers, toolchain, mathlib, axioms } from './atlas.mjs';

process.chdir( fileURLToPath( new URL( '.', import.meta.url ) ) );
const out = resolve( '.lake/build/lib/lean' );
await mkdir( resolve( out, 'Nonlocal' ), { recursive: true } );
const lib = process.env.LEAN_PATH || '';
const env = { ...process.env, LEAN_PATH: out + delimiter + lib };
const lean = ( ...args ) => execFileSync( 'lean', args, { encoding: 'utf8', env } );
const ver = lean( '--version' );
assert( ver.includes( 'version ' + toolchain.split( ':v' )[ 1 ] + ',' ), ver );
const deps = lib.split( delimiter );
const root = deps.find( ( p ) => /[\\/]mathlib[\\/]\.lake[\\/]build[\\/]lib[\\/]lean[\\/]?$/i.test( p ) );
assert( root, 'Missing mathlib in LEAN_PATH. Run lake env node check.mjs' );
const rev = execFileSync( 'git', [ '-C', resolve( root, '../../../..' ), 'rev-parse', 'HEAD' ], {
    encoding: 'utf8',
} );
assert.equal( rev.trim(), mathlib );
const modules = {};
for ( const id of papers ) {
    const { source, sha256, steps } = await readModule( id );
    assert( !/\b(sorry|admit|axiom|sorryAx|native_decide|unsafe)\b/.test( source ), id );
    const output = lean( '-o', resolve( out, 'Nonlocal', id + '.olean' ), 'Nonlocal/' + id + '.lean' );
    console.log( output.trim() );
    assert( !/sorryAx|warning:|error:/.test( output ), id );
    const declarations = {};
    for ( const { name } of Object.values( steps ) ) {
        const label = "'Nonlocal." + id + '.' + name + "' depends on axioms: ";
        const rows = output.split( /\r?\n/ ).filter( ( line ) => line.startsWith( label ) );
        assert.equal( rows.length, 1, label );
        const used = rows[ 0 ].slice( label.length + 1, -1 ).split( ', ' );
        assert.deepEqual( used, axioms, name );
        declarations[ name ] = used;
    }
    modules[ id ] = { sha256, declarations };
}
lean( 'Nonlocal.lean' );
const result = { toolchain, mathlib, modules };
if ( process.argv.includes( '--record' ) ) {
    await writeFile( 'audit.json', JSON.stringify( result, null, 2 ) + '\n' );
} else {
    assert.deepEqual( result, JSON.parse( await readFile( 'audit.json', 'utf8' ) ) );
}
console.log( 'Checked all modules and the combined import. Source-paper fidelity remains open.' );
