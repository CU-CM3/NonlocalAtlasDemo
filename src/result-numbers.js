const label =
    /^(Theorem|Lemma|Proposition|Corollary|Example|Figure|Table) (?:[A-Z]\.)?\d+(?:\.\d+)*$/;
export const reference =
    /\b(Theorem|Lemma|Proposition|Corollary|Example|Figure|Table)s?\s+((?:[A-Z]\.)?\d+(?:\.\d+)*)\b(?!\.\d)(?:\s+(?:and|or)\s+((?:[A-Z]\.)?\d+(?:\.\d+)*)\b(?!\.\d))?/g;

export function numberOf( claim ) {
    if ( label.test( claim.number ) ) return claim.number;
    // Some contributions keep their original theorem number in the locator.
    // Accept it only when the statement itself opens with that exact label.
    if ( claim.number === 'Contribution' ) {
        const start = claim.statement?.match( /^(Theorem \d+(?:\.\d+)*) (?:states|gives)\b/ );
        const locations = [ ...( claim.locator || '' ).matchAll( reference ) ];
        if ( start && locations.length === 1 && locations[ 0 ][ 0 ] === start[ 1 ] ) return start[ 1 ];
    }
}

// Some Atlas versions have a number but no claimKind. Keep the record
// intact. A compound label still identifies one result and one check.
const numbered =
    /^(Theorem|Lemma|Proposition|Corollary|Remark|Example|Table|Figure|Algorithm)s? ((?:[A-Z]\.)?\d+(?:\.\d+)*[a-z]?)(?:(?:\s*[–-]\s*| and )(?:(Theorem|Lemma|Proposition|Corollary|Remark|Example|Table|Figure|Algorithm) )?((?:[A-Z]\.)?\d+(?:\.\d+)*[a-z]?))?$/;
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

export function resultNumber( claim, section ) {
    const { label, via } = displayNumber( claim, section );
    const names = labelsFor(
        section === 'numerical' ? label.replace( /^Survey (?=Figure )/, '' ) : label,
    );
    const caption =
        claim.extractionStatus === 'derived_example'
            ? 'Atlas example'
            : label === 'Contribution'
              ? ''
              : label;
    return { label, names, via, caption };
}

export function resultCaption( { numbering, section } ) {
    return numbering.caption || ( section === 'theory' ? 'Theory' : 'Numerical' );
}
