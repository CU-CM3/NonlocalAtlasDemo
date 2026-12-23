import { execFileSync } from 'node:child_process';
import { existsSync } from 'node:fs';
import { readFile, writeFile } from 'node:fs/promises';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { parse, tokenizer, tokTypes } from 'acorn';
import { format } from 'prettier';
import { parse as parseComponent } from 'vue/compiler-sfc';

const root = fileURLToPath( new URL( '../', import.meta.url ) );
const options = JSON.parse( await readFile( new URL( '../.prettierrc.json', import.meta.url ), 'utf8' ) );
// The independently checked Lean snapshot includes pinned scripts and source hashes.
const sourcePatterns = [
    '*.js',
    '*.mjs',
    '*.css',
    '*.html',
    '*.vue',
    ':!src/vendor/**',
    ':!kernel/**',
];

function repositorySources() {
    const listing = execFileSync(
        'git',
        [ 'ls-files', '--cached', '--others', '--exclude-standard', '-z', '--', ...sourcePatterns ],
        { cwd: root, encoding: 'utf8' },
    );
    return listing
        .split( '\0' )
        .filter( Boolean )
        .map( ( name ) => path.join( root, name ) )
        .filter( existsSync );
}

function padDelimiters( source, inline = false ) {
    // Use syntax tokens so delimiters in TeX, regexes, comments and template text stay literal.
    const insertions = new Set();
    function pad( offset, neighbor, matchingDelimiter ) {
        if ( neighbor !== matchingDelimiter && !/\s/u.test( neighbor ) ) insertions.add( offset );
    }
    const syntax = { ecmaVersion: 'latest', sourceType: 'module' };
    // Vue directives such as v-for can contain fragments instead of complete JS programs.
    const tokens = inline ? tokenizer( source, syntax ) : [];
    if ( !inline ) parse( source, { ...syntax, onToken: tokens } );
    for ( const { type, start, end } of tokens ) {
        if ( type === tokTypes.parenL ) pad( end, source[ end ], ')' );
        if ( type === tokTypes.parenR ) pad( start, source[ start - 1 ], '(' );
        if ( type === tokTypes.bracketL ) pad( end, source[ end ], ']' );
        if ( type === tokTypes.bracketR ) pad( start, source[ start - 1 ], '[' );
    }

    let result = '';
    let previous = 0;
    for ( const offset of insertions ) {
        result += source.slice( previous, offset ) + ' ';
        previous = offset;
    }
    return result + source.slice( previous );
}

function padComponent( source ) {
    const { descriptor, errors } = parseComponent( source );
    if ( errors.length ) throw errors[ 0 ];
    const parts = [ descriptor.script, descriptor.scriptSetup ].filter( Boolean );

    function collectExpressions( node ) {
        if ( node.content?.loc ) parts.push( node.content );
        for ( const prop of node.props ?? [] ) {
            if ( prop.exp ) parts.push( prop.exp );
        }
        for ( const child of node.children ?? [] ) collectExpressions( child );
    }
    if ( descriptor.template?.ast ) collectExpressions( descriptor.template.ast );

    // Apply edits from the end so the compiler's source offsets stay valid.
    parts.sort( ( a, b ) => b.loc.start.offset - a.loc.start.offset );
    for ( const { loc, content, type } of parts ) {
        // HTML entities can make the decoded expression differ from the raw markup.
        if ( content !== loc.source ) continue;
        const padded = padDelimiters( content, type !== 'script' );
        source = source.slice( 0, loc.start.offset ) + padded + source.slice( loc.end.offset );
    }
    return source;
}

const [ mode, ...paths ] = process.argv.slice( 2 );
if ( mode !== '--check' && mode !== '--write' ) {
    throw new Error( 'Use --check or --write followed by optional source paths.' );
}
const files = paths.length ? paths.map( ( name ) => path.resolve( name ) ) : repositorySources();
let differences = 0;
for ( const file of files ) {
    const source = await readFile( file, 'utf8' );
    const formatted = await format( source, { ...options, filepath: file } );
    let expected = formatted;
    if ( /\.m?js$/u.test( file ) ) expected = padDelimiters( formatted );
    if ( file.endsWith( '.vue' ) ) expected = padComponent( formatted );
    if ( source === expected ) continue;

    differences++;
    if ( mode === '--write' ) await writeFile( file, expected );
    console.log( path.relative( process.cwd(), file ) );
}

if ( mode === '--check' && differences ) process.exitCode = 1;
console.log(
    `Checked ${files.length} files. ${differences} ${mode === '--write' ? 'updated' : 'need formatting'}.`,
);
