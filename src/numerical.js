// A check is deliberately pinned to one mathematical record and edition.
// A later version or a different experiment requires its own registration.
export const studyFile = 'data/replications.json';
export const studyUrl = './' + studyFile;
export const studies = {
    'N3-figure-1@1': {
        grade: 'run',
        alternative: 'Match the local mean',
        summary:
            'All three constant-element profiles in Figure 1 are reproduced at the plotted cell centers.',
        scope: 'Example 3 at δ = h. A separate comparison to the locked 2017 PDF checked all 1,072 plotted coordinates. Maximum deviations in either direction were below 0.26 pt for the stars and 0.003 pt for the finer marks. The free additive constant is inferred. This reconstruction does not use the authors’ code.',
        fingerprint: '5dc7983b6b5948a29184012876bfef4a203cdbb111ddbc06cd2275a2234a576b',
        paperSha256: '5d8632c6bf3f46f409dc0aca2122fc13286bd7673268cb716ecdda1967c64565',
    },
    'M1-result-7@1': {
        grade: 'some',
        alternative: 'Use a 16 × 16 grid',
        summary:
            'The six reduced-grid trials recover the trend in Figure 5.1 with SSI1 slopes of 0.87–1.00 and SSI2 slopes of 1.98–2.02.',
        scope: 'Example 5.1. The six parameter pairs, time steps, final time and fine time reference match the paper. The replay uses 24 × 24 points in place of 1,024 × 1,024, so it cannot establish spatial resolution or reproduce each plotted error. The start-up step uses SSI1 with A = 2.',
        fingerprint: 'a8adc7ceaf7adf15c4ec0610a5e79e706245c83a138cfecd309689730b670c4d',
        paperSha256: '409d56d78f93b1d157da74731e57d1c5faf64ff0cd78102551e832b99f2789b5',
    },
    'N7-result-5@1': {
        grade: 'run',
        alternative: 'Perturb the grid',
        summary:
            'All six uniform meshes reproduce the two error norms and spectral condition number in Table 1.',
        scope: 'Example 1 on (0,1), including the exterior jump. The check covers the 18 tabulated measurements for the manufactured solution. It makes no inference about other loads or a general convergence theorem.',
        fingerprint: 'ca1b0eaf15e0f17209293dcd9c070c7438a55d63161586cb536a3eea855a90f4',
        paperSha256: '2d674182350e3909a9f9cf7bc45fbe53a5540c7e7a764cd299b1e1fc9fda44c9',
    },
    'N7-result-6@1': {
        grade: 'some',
        alternative: 'Change the seed',
        summary: 'Pinning the two interface nodes gives approximately second-order L² convergence.',
        scope: 'Example 2, Tables 4–5. The runs use a specified random sequence. The sequence used by the authors is unknown. Compare rates and the effect of fixing both interfaces.',
        fingerprint: 'd200155a499be07fa10fccc7c3a363f958f1568e72252625578bff9382b5b1b6',
        paperSha256: '2d674182350e3909a9f9cf7bc45fbe53a5540c7e7a764cd299b1e1fc9fda44c9',
    },
    'N7-result-7@1': {
        grade: 'some',
        alternative: 'Change the seed',
        summary:
            'Uniform-grid errors agree with Table 6. The seeded grid also gives approximately second-order solution errors.',
        scope: 'Example 3, Tables 6–7. All ten uniform errors agree at printed precision. The perturbed-grid comparison in Table 7 is limited to a new random sequence.',
        fingerprint: 'ce72d6d23c4c19046f6b2e5de76e02ef63e766d6a248b5f730acd3e18accccbf',
        paperSha256: '2d674182350e3909a9f9cf7bc45fbe53a5540c7e7a764cd299b1e1fc9fda44c9',
    },
    'N9-result-7@1': {
        grade: 'some',
        alternative: 'Double the frequency grid',
        summary:
            'The two highlighted multipliers change sign on the frequency interval in Figure 3.1.',
        scope: 'All six exponents are sampled at δ = 1. We locate the first sampled sign changes by bisection. The original plotting grid is unavailable, and a positive sample does not establish positivity between points.',
        fingerprint: '9fb4f73f81402e382ad3b44302e54c566c635aa0fca9f9d850d6fabd181f28e2',
        paperSha256: 'a358a2d10fd5e67fba13470bc4aeb7f3e34bbabdeed3c1f805d4ad3d1445cca5',
    },
    'S15-result-7@1': {
        grade: 'some',
        alternative: 'Raise Fourier cutoff',
        summary: 'Separating the exact jump sharply reduces the sampled oscillation near π.',
        scope: 'Figure 2, periodic sign data. The horizon, mode cutoff and sample points are explicit reconstruction choices. The comparison uses a longer reference series with a tail bound.',
        fingerprint: '2ea95b167a469786490e78b06ffa8c4091bc408ece3420ffb98b4608decb8419',
        paperSha256: 'b56eb9232a7bc835006c503575731745dcb2c91592943477340cd99a6187f77e',
    },
    'N12-result-5@1': {
        grade: 'some',
        alternative: 'Quadruple the grid',
        summary: 'The four moment residuals do not vanish together on the sampled grid.',
        scope: 'Figure 4, equations (46)–(49) and Appendix A. Reconstructed areas for four exponents on the stated interval. Sampling covers finitely many ratios. The text was read from the dated manuscript. Its PDF checksum is unavailable.',
        fingerprint: 'e7ad15a4ae68527e2f60e6c6b50b785943f7cf78d5ff07038023499c9e6a8a45',
        paperSha256: null,
    },
    'T2-result-3@1': {
        grade: 'some',
        alternative: 'Use a tapered kernel',
        summary:
            'The pairwise update preserves mass and reduces to the nearest-neighbor rule at small horizons.',
        scope: 'An Atlas test of (3.2)–(3.7) on periodic samples with one monotone flux. This checks a finite collection of parameters and is separate from the algebraic argument.',
        fingerprint: 'e7e308db20ae15ec98e09acf95db7fbb99b49afc207405d89c724198926fb660',
        paperSha256: '0ff83706664785996349dbf849680fbc1506a8e0be95bfe08fe28de45e63cc32',
    },
    'N15-result-7@1': {
        grade: 'some',
        alternative: 'Refine one more level',
        summary:
            'Uniform linear elements recover energy orders close to 2 − s in all four cases of Table 2.',
        scope: 'For (5.1) on the interval we compute the Galerkin projection of the zero-extended sine. The paper gives rates without a full mesh sequence, so this compares independent refinements.',
        fingerprint: '618d3b318b2bf419f49cbbc3d309932b340175346c8a99735ff1ad653c636ac5',
        paperSha256: '5c25ff0970a30e9c88b123f3a3cfab1c5fe6990aabcf8c0dff528b59bcf9c453',
    },
};

export function studyCommand( id ) {
    return 'node reproduce.mjs ' + id;
}

export function recordedStudy( record ) {
    const id = record?.claimId;
    if ( !Object.hasOwn( studies, id ) ) return null;
    const s = studies[ id ];
    return record.id === 'replay-' + id &&
        record.kind === 'numerical' &&
        record.status === 'passed' &&
        record.widget === 'numerical-replay' &&
        record.url === studyUrl &&
        record.scope === s.scope &&
        record.summary === s.summary &&
        record.command === studyCommand( id ) &&
        /^[a-f0-9]{64}$/.test( record.artifactSha256 )
        ? s
        : null;
}

export function isStudyRecord( record ) {
    return (
        record.widget === 'numerical-replay' ||
        record.url === studyUrl ||
        record.id?.startsWith( 'replay-' )
    );
}

// Retain exactly the verified bytes for the lifetime of this release.
// A download must not refetch a different file with the same URL.
const archives = new Map();
function retain( path, bytes ) {
    const link = URL.createObjectURL( new Blob( [ bytes ], { type: 'application/json' } ) );
    if ( archives.has( path ) ) URL.revokeObjectURL( archives.get( path ) );
    archives.set( path, link );
}
export function archiveHref( path ) {
    return archives.get( path ) || '';
}

export const interiorId = 'N3-interior-demo@1';
export const interiorUrl = './data/experiment.json';
export function isInteriorRecord( e ) {
    return (
        e.id === 'evidence-N3-interior' || e.url === interiorUrl || e.widget === 'interior-midpoint'
    );
}

export async function checkInterior( atlas, matchesDigest ) {
    const results = atlas.evidence.filter( isInteriorRecord );
    const c = atlas.claims.find( ( claim ) => claim.id === interiorId );
    if ( !results.length && !c ) return true;
    const [ r ] = results;
    if (
        results.length !== 1 ||
        r.id !== 'evidence-N3-interior' ||
        r.claimId !== interiorId ||
        r.kind !== 'numerical' ||
        r.widget !== 'interior-midpoint' ||
        r.url !== interiorUrl ||
        r.status !== 'passed' ||
        c?.extractionStatus !== 'derived_example' ||
        c.section !== 'numerical'
    )
        return false;
    const response = await fetch( interiorUrl, { cache: 'no-cache' } );
    if ( !response.ok ) return false;
    const bytes = await response.arrayBuffer();
    if ( !( await matchesDigest( bytes, r.artifactSha256 ) ) ) return false;
    const run = JSON.parse( new TextDecoder().decode( bytes ) );
    if (
        run.experiment !== 'N3 interior constant-kernel operator' ||
        run.source !== c.sourceUrl ||
        !run.corrected ||
        !run.uncorrected
    )
        return false;
    retain( interiorUrl, bytes );
    return true;
}

// Verify a release as a unit, including the offline program, before it can
// supply a blue mark. An unavailable replay does not hide unrelated proofs.
export async function readStudies( atlas, matchesDigest ) {
    const records = atlas.evidence.filter( isStudyRecord );
    if ( !records.length ) return null;
    const digest = records[ 0 ].artifactSha256;
    const response = await fetch( studyUrl, { cache: 'no-cache' } );
    if ( !response.ok ) throw new Error( 'Numerical record unavailable' );
    const bytes = await response.arrayBuffer();
    if ( !( await matchesDigest( bytes, digest ) ) ) throw new Error( 'Numerical record mismatch' );
    const data = JSON.parse( new TextDecoder().decode( bytes ) );
    if (
        data.schema !== 1 ||
        typeof data.source !== 'string' ||
        !( await matchesDigest( new TextEncoder().encode( data.source ), data.sourceSha256 ) ) ||
        Object.keys( data.results ).length !== records.length ||
        new Set( records.map( ( r ) => r.claimId ) ).size !== records.length
    )
        throw new Error( 'Numerical bundle mismatch' );
    for ( const e of records ) {
        const s = recordedStudy( e );
        const r = data.results[ e.claimId ];
        const c = atlas.claims.find( ( c ) => c.id === e.claimId );
        if (
            !s ||
            !r ||
            e.artifactSha256 !== digest ||
            r.id !== e.claimId ||
            r.grade !== s.grade ||
            r.scope !== s.scope ||
            r.fingerprint !== s.fingerprint ||
            r.paperSha256 !== s.paperSha256 ||
            c?.section !== 'numerical' ||
            c.sourceVersion !== r.edition ||
            c.sourceUrl !== r.url ||
            c.locator !== r.locator ||
            r.run?.claimId !== c.id ||
            ( e.claimId === 'N3-figure-1@1' &&
                ( typeof r.figureCheck !== 'string' ||
                    !r.figureCheck.includes( s.paperSha256 ) ||
                    !( await matchesDigest(
                        new TextEncoder().encode( r.figureCheck ),
                        r.figureCheckSha256,
                    ) ) ) ) ||
            ( e.claimId !== 'N3-figure-1@1' &&
                ( r.figureCheck !== undefined || r.figureCheckSha256 !== undefined ) ) ||
            r.run?.alternate !== false
        )
            throw new Error( 'Numerical result mismatch' );
    }
    retain( studyUrl, bytes );
    return { ...data, digest };
}
