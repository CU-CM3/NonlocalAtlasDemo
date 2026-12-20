import { numberOf } from './mentions.js';

// Option text, tooltips and accessible names cannot contain MathML.
// Keep unfamiliar expressions intact and leave the source title alone.
const compactMath = new Map( [
    [ 'L^2', 'L²' ],
    [ 'H^1', 'H¹' ],
    [ 'H^{-1}', 'H⁻¹' ],
    [ '\\delta^2', 'δ²' ],
    [ 'd_j=-d_j^*', 'dⱼ = −dⱼ*' ],
] );
export function textTitle( title ) {
    return title?.replace( /\\\((.*?)\\\)/g, ( source, tex ) => compactMath.get( tex ) ?? source );
}

// Some Atlas versions have a number but no claimKind. Keep the record
// intact. A compound label still identifies one result and one check.
const numbered =
    /^(Theorem|Lemma|Proposition|Corollary|Remark|Example|Table|Figure|Algorithm)s? (\d+(?:\.\d+)*[a-z]?)(?:(?:\s*[–-]\s*| and )(?:(Theorem|Lemma|Proposition|Corollary|Remark|Example|Table|Figure|Algorithm) )?(\d+(?:\.\d+)*[a-z]?))?$/;
const primary =
    /^(?:Theorem|Lemma|Corollary|Proposition)s? \d+(?:\.\d+)*(?:[–-]\d+(?:\.\d+)*)?(?=,| and Eq\.|$)/;

function labelsFor( label ) {
    const parts = numbered.exec( label );
    if ( !parts ) return [];
    const [ , kind, first, next, second ] = parts;
    const labels = [ kind + ' ' + first ];
    // Only the two printed numbers are searchable in a range.
    if ( second ) labels.push( ( next || kind ) + ' ' + second );
    return labels;
}

function displayNumber( claim, section ) {
    const label = claim.number || '';
    if (
        section === 'theory' &&
        !claim.claimKind &&
        label === 'Contribution' &&
        claim.extractionStatus === 'full_text_statement'
    ) {
        // The statement can name its own theorem. Require the same number
        // at the source, or a numbered result at the start of the locator.
        const exact = numberOf( claim );
        if ( exact ) return { label: exact, via: 'statement' };
        if ( /^Theorems? \d/.test( claim.statement ) ) return { label, via: 'number' };
        const first = claim.locator?.match( primary );
        if ( first ) return { label: first[ 0 ], via: 'locator' };
    }
    return { label, via: 'number' };
}

// Use only printed numbers for the equipment beside a dish. A figure
// that also names a table still has a single antenna and a single check.
function roofDesign( shape, names ) {
    if ( shape === 'dish' ) {
        const kinds = new Set( names.map( ( name ) => name.split( ' ' )[ 0 ] ) );
        if ( kinds.has( 'Figure' ) && kinds.has( 'Table' ) ) return 'figureTable';
        for ( const kind of [ 'Figure', 'Table', 'Example', 'Algorithm' ] )
            if ( kinds.has( kind ) ) return kind.toLowerCase();
    }
    if ( shape === 'tower' && names.length > 1 ) return 'paired';
    if ( shape === 'hall' ) {
        if ( names[ 0 ]?.startsWith( 'Proposition ' ) ) return 'rotunda';
        if ( names[ 0 ]?.startsWith( 'Corollary ' ) ) return 'wings';
        if ( names[ 0 ]?.startsWith( 'Lemma ' ) ) return 'terrace';
    }
    return shape;
}

export function buildingRecord( claim, section, index = [] ) {
    const { label, via } = displayNumber( claim, section );
    const names = labelsFor(
        section === 'numerical' ? label.replace( /^Survey (?=Figure )/, '' ) : label,
    );
    const theorem = claim.claimKind
        ? claim.claimKind === 'theorem'
        : names.some( ( item ) => item.startsWith( 'Theorem ' ) );
    const shape = section === 'numerical' ? 'dish' : theorem ? 'tower' : 'hall';
    const indexed = shape === 'tower' && !!index?.includes( label );
    return { shape, design: roofDesign( shape, names ), label, names, via, indexed };
}

const designs = {
    theory: [
        [ 'single-theorem', 'tower', 'Single theorem', 'Single antenna' ],
        [ 'grouped-theorem', 'paired', 'Grouped theorem', 'Two antennas' ],
        [ 'lemma', 'terrace', 'Lemma', 'Stepped roof' ],
        [ 'proposition', 'rotunda', 'Proposition', 'Octagonal roof' ],
        [ 'corollary', 'wings', 'Corollary', 'Two wings' ],
        [ 'other-theory', 'hall', 'Other theory', 'Hall with a silo' ],
    ],
    numerical: [
        [ 'algorithm', 'algorithm', 'Algorithm', 'Processor chips' ],
        [ 'figure', 'figure', 'Figure', 'Two lenses' ],
        [ 'table', 'table', 'Table', 'Two grids' ],
        [ 'figure-table', 'figureTable', 'Figure and table', 'One lens and one grid' ],
        [ 'numbered-example', 'example', 'Numbered example', 'Four small drums' ],
        [ 'other-numerical', 'dish', 'Other numerical work', 'Striped panels' ],
    ],
};

// The address describes the result, independently of the model used to draw it.
export const designGroups = Object.entries( designs ).map( ( [ section, types ] ) => ( {
    section,
    groups: types.map( ( [ key, design, name, detail ] ) => ( { section, key, design, name, detail } ) ),
} ) );
export const designByKey = new Map(
    designGroups.flatMap( ( { groups } ) => groups.map( ( row ) => [ row.key, row ] ) ),
);

// Each record belongs to one row. Retain a selected filter even when a
// reader opens a paper with no buildings of that type.
export function buildingTypes( sites, selected ) {
    return designGroups
        .map( ( { section, groups } ) => ( {
            section,
            groups: groups
                .map( ( type ) => ( {
                    ...type,
                    sites: sites.filter( ( row ) => row.building.design === type.design ),
                } ) )
                .filter( ( row ) => row.sites.length || row.key === selected ),
        } ) )
        .filter( ( row ) => row.groups.length );
}

// Size a two-line caption for the building code and the source label.
export function buildingCaption( site ) {
    const number = site.building.label;
    if ( !number || number === 'Contribution' || number.length > 24 ) return;
    return { number, w: Math.ceil( number.length * 7.25 + 17 ), h: 37 };
}
