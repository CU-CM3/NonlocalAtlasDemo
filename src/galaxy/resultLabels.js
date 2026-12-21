import { resultNumber } from '../result-numbers.js';

export { textTitle } from '../reading.js';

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

export function buildingRecord( claim, section, index = [], number = resultNumber( claim, section ) ) {
    const { label, names, via } = number;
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
