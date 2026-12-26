// Independent numerical checks for fixed Atlas results. No server or third-party code.
// All reference rows are computed from the stated inputs in IEEE 754 double precision.
// The columns headed "Paper" contain transcribed comparison values only.
const { abs, cos, exp, log2, max, min, PI, sin, sqrt } = Math;

function requireValue( test, message ) {
    if ( !test ) throw new Error( message );
}

function matrix( n ) {
    return Array.from( { length: n }, () => new Float64Array( n ) );
}

// Cholesky solve for a symmetric positive definite matrix, with a residual check
// against the unchanged matrix on the actual right hand side.
function solve( a, b ) {
    const n = b.length;
    const l = matrix( n );
    const v = Float64Array.from( b );
    for ( let i = 0; i < n; ++i ) {
        for ( let j = 0; j <= i; ++j ) {
            let x = a[ i ][ j ];
            for ( let k = 0; k < j; ++k ) x -= l[ i ][ k ] * l[ j ][ k ];
            if ( i === j ) {
                requireValue( x > 0, 'Nonpositive pivot' );
                l[ i ][ i ] = sqrt( x );
            } else {
                l[ i ][ j ] = x / l[ j ][ j ];
                v[ i ] -= l[ i ][ j ] * v[ j ];
            }
        }
        v[ i ] /= l[ i ][ i ];
    }
    for ( let i = n - 1; i >= 0; --i ) {
        for ( let j = i + 1; j < n; ++j ) v[ i ] -= l[ j ][ i ] * v[ j ];
        v[ i ] /= l[ i ][ i ];
    }
    for ( let i = 0; i < n; ++i ) {
        let residual = -b[ i ];
        for ( let j = 0; j < n; ++j ) residual += a[ i ][ j ] * v[ j ];
        requireValue( abs( residual ) < 2e-10 * ( 1 + abs( b[ i ] ) ), 'Solve residual' );
    }
    return v;
}

// Householder tridiagonalization and a Sturm count. The original problem
// has positive eigenvalues. The maximum absolute row sum is an upper bound.
function conditionNumber( a ) {
    const n = a.length;
    const bound = max( ...a.map( ( row ) => row.reduce( ( s, v ) => s + abs( v ), 0 ) ) );
    const u = new Float64Array( n );
    const v = new Float64Array( n );
    const squared = new Float64Array( n );
    for ( let k = 0; k < n - 1; ++k ) {
        let len2 = 0;
        for ( let i = k + 1; i < n; ++i ) {
            u[ i ] = a[ i ][ k ];
            len2 += u[ i ] ** 2;
        }
        squared[ k + 1 ] = len2;
        if ( len2 === 0 ) continue;
        const shift = u[ k + 1 ] < 0 ? -sqrt( len2 ) : sqrt( len2 );
        const norm = sqrt( 2 * ( len2 + u[ k + 1 ] * shift ) );
        u[ k + 1 ] += shift;
        for ( let i = k + 1; i < n; ++i ) u[ i ] /= norm;
        let dot = 0;
        for ( let i = k + 1; i < n; ++i ) {
            let sum = 0;
            for ( let j = k + 1; j < n; ++j ) sum += a[ i ][ j ] * u[ j ];
            v[ i ] = sum;
            dot += sum * u[ i ];
        }
        for ( let i = k + 1; i < n; ++i ) v[ i ] = 2 * ( v[ i ] - dot * u[ i ] );
        for ( let i = k + 1; i < n; ++i )
            for ( let j = k + 1; j < n; ++j ) a[ i ][ j ] -= u[ i ] * v[ j ] + v[ i ] * u[ j ];
    }
    function eigen( rank ) {
        let lo = 0,
            hi = bound;
        for ( let k = 0; k < 55; ++k ) {
            const x = ( lo + hi ) / 2;
            let count = 0,
                pivot = 1;
            for ( let i = 0; i < n; ++i ) {
                pivot = a[ i ][ i ] - x - squared[ i ] / pivot;
                if ( abs( pivot ) < 1e-150 ) pivot = -1e-150;
                if ( pivot < 0 ) ++count;
            }
            if ( count < rank ) lo = x;
            else hi = x;
        }
        return ( lo + hi ) / 2;
    }
    return eigen( n ) / eigen( 1 );
}

const r3 = sqrt( 3 / 5 );
const gauss = [
    [ ( 1 - r3 ) / 2, 5 / 18 ],
    [ 0.5, 4 / 9 ],
    [ ( 1 + r3 ) / 2, 5 / 18 ],
];
const delta = 0.4;

// N7, (5.1)–(5.4). We use linear elements in the open interval. The two
// one-sided endpoint degrees of freedom are free. All exterior values vanish.
function mesh( m, seed, pin ) {
    const n = ( 5 * m ) / 2;
    const grid = [ 0 ];
    let state = seed;
    for ( let i = 1; i < n; ++i ) {
        state = ( Math.imul( state, 1664525 ) + 1013904223 ) >>> 0;
        const fixed = pin && ( i === m || i === n - m );
        const offset = !seed || fixed ? 0 : 0.2 * ( state / 4294967296 - 0.5 );
        grid.push( ( i + offset ) / n );
    }
    return [ ...grid, 1 ];
}

// Integrate a kernel times the two y-hats on [left,right]. Both factors
// are affine here, including on each side of the triangular peak.
function addPair( grid, a, i, j, x, left, right, wl, wr, triangle ) {
    const width = grid[ j + 1 ] - grid[ j ];
    const p = ( left - grid[ j ] ) / width;
    const q = ( right - grid[ j ] ) / width;
    const kl = triangle ? ( 1 - abs( left - x ) / delta ) / delta : 0.5 / delta;
    const kr = triangle ? ( 1 - abs( right - x ) / delta ) / delta : 0.5 / delta;
    const yr = ( ( right - left ) * ( ( 2 * p + q ) * kl + ( p + 2 * q ) * kr ) ) / 6;
    const yl = ( ( right - left ) * ( kl + kr ) ) / 2 - yr;
    a[ i ][ j ] -= wl * yl;
    a[ i ][ j + 1 ] -= wl * yr;
    a[ i + 1 ][ j ] -= wr * yl;
    a[ i + 1 ][ j + 1 ] -= wr * yr;
}

function discreteSolution( example, m, seed = 0, pin = false ) {
    const grid = mesh( m, seed, pin );
    const n = grid.length;
    const a = matrix( n );
    const b = new Float64Array( n );
    const triangle = example === 3;
    for ( let i = 0; i + 1 < n; ++i ) {
        const left = grid[ i ],
            right = grid[ i + 1 ],
            h = right - left;
        a[ i ][ i ] += h / 3;
        a[ i + 1 ][ i + 1 ] += h / 3;
        a[ i ][ i + 1 ] += h / 6;
        a[ i + 1 ][ i ] += h / 6;
        // Split at each translated knot so the outer integration for the
        // matrix is exact on nonuniform grids as well.
        const cuts = [ left, right ];
        for ( const y of grid )
            for ( const x of [ y - delta, y + delta ] )
                if ( left + 1e-14 < x && x < right - 1e-14 ) cuts.push( x );
        cuts.sort( ( x, y ) => x - y );
        for ( let p = 1; p < cuts.length; ++p ) {
            const width = cuts[ p ] - cuts[ p - 1 ];
            for ( const [ point, weight ] of gauss ) {
                const x = cuts[ p - 1 ] + point * width;
                const low = max( 0, x - delta ),
                    high = min( 1, x + delta );
                const wr = ( weight * width * ( x - left ) ) / h;
                const wl = weight * width - wr;
                const f = triangle
                    ? 0.01 * exp( 6 * x )
                    : example === 2
                      ? exp( x )
                      : x * x - ( high ** 3 - low ** 3 ) / ( 6 * delta );
                b[ i ] += wl * f;
                b[ i + 1 ] += wr * f;
                for ( let j = 0; j + 1 < n && grid[ j ] < high; ++j ) {
                    const lo = max( low, grid[ j ] ),
                        hi = min( high, grid[ j + 1 ] );
                    if ( hi <= lo ) continue;
                    if ( triangle && lo < x && x < hi ) {
                        addPair( grid, a, i, j, x, lo, x, wl, wr, true );
                        addPair( grid, a, i, j, x, x, hi, wl, wr, true );
                    } else addPair( grid, a, i, j, x, lo, hi, wl, wr, triangle );
                }
            }
        }
    }
    for ( let i = 0; i < n; ++i )
        for ( let j = 0; j < i; ++j )
            requireValue( abs( a[ i ][ j ] - a[ j ][ i ] ) < 1e-12, 'Galerkin symmetry' );
    const values = solve( a, b );
    return { grid, values, condition: example === 1 ? conditionNumber( a ) : null };
}

function gridError( solution, finer ) {
    const { grid, values } = solution;
    const cuts = finer ? [ ...new Set( grid.concat( finer.grid ) ) ].sort( ( a, b ) => a - b ) : grid;
    let error = 0,
        derivative = 0,
        i = 0,
        j = 0;
    for ( let k = 1; k < cuts.length; ++k ) {
        const a = cuts[ k - 1 ],
            h = cuts[ k ] - a;
        while ( grid[ i + 1 ] <= a ) ++i;
        const slope = ( values[ i + 1 ] - values[ i ] ) / ( grid[ i + 1 ] - grid[ i ] );
        let refSlope = 0;
        if ( finer ) {
            while ( finer.grid[ j + 1 ] <= a ) ++j;
            refSlope =
                ( finer.values[ j + 1 ] - finer.values[ j ] ) / ( finer.grid[ j + 1 ] - finer.grid[ j ] );
        }
        for ( const [ t, w ] of gauss ) {
            const x = a + h * t;
            const target = finer ? finer.values[ j ] + refSlope * ( x - finer.grid[ j ] ) : x * x;
            const diff = values[ i ] + slope * ( x - grid[ i ] ) - target;
            error += h * w * diff ** 2;
            derivative += h * w * ( slope - ( finer ? refSlope : 2 * x ) ) ** 2;
        }
    }
    return [ sqrt( error ), sqrt( derivative ) ];
}

// Each check has one recorded run. The second setting is an exploration,
// which does not change either the saved evidence or its verification scope.
function printed( value, reference, digits = 3 ) {
    return Number( value.toPrecision( digits ) ) === reference;
}

function tableOne( alternate ) {
    const cells = [ 4, 8, 16, 32, 64, 128 ];
    const paper = [
        [ 7.45e-4, 5.77e-2, 5.8875 ],
        [ 1.86e-4, 2.89e-2, 6.7743 ],
        [ 4.66e-5, 1.44e-2, 6.9926 ],
        [ 1.16e-5, 7.22e-3, 7.0294 ],
        [ 2.91e-6, 3.61e-3, 7.0282 ],
        [ 7.28e-7, 1.8e-3, 7.0225 ],
    ];
    const rows = cells.map( ( m, i ) => {
        const solution = discreteSolution( 1, m, alternate ? 2017 : 0 );
        const [ l2, grad ] = gridError( solution );
        const [ l, g, c ] = paper[ i ];
        if ( !alternate ) {
            requireValue(
                printed( l2, l ) && printed( grad, g ) && Number( solution.condition.toFixed( 4 ) ) === c,
                'Table 1 discrepancy at ' + m,
            );
        }
        return [ m, l2, l, grad, g, solution.condition, c ];
    } );
    return {
        inputs: alternate
            ? 'Jitter ≤ 0.1h · seed 2017 · δ = 0.4'
            : 'Uniform P1 · δ = 0.4 · u(x) = x²',
        headline: alternate
            ? 'Perturbed grid compared with the uniform table'
            : '18 of 18 entries match at the printed precision',
        method: 'Both endpoint values are free on the interior side. The exterior is zero. Integrate the constant kernel against linear hats, solve by Cholesky and compare with x². Reduce the symmetric matrix to tridiagonal form to bracket its extreme eigenvalues.',
        columns: [
            'δ/h',
            'L² error',
            'Paper L²',
            'Derivative',
            'Paper derivative',
            'Condition',
            'Paper cond.',
        ],
        rows,
        plot: {
            x: 'δ/h',
            y: 'Error',
            labels: [ 'L²', 'Derivative' ],
            logX: true,
            logY: true,
            points: rows.map( ( r ) => [ r[ 0 ], r[ 1 ], r[ 3 ] ] ),
        },
    };
}

function meshComparison( example, alternate ) {
    const seed = alternate ? 2021 : 2017;
    const pins = example === 2;
    const reference = pins
        ? [ 6.98e-3, 1.72e-3, 4.1e-4, 1.01e-4, 2.49e-5 ]
        : [ 1.18e-2, 2.74e-3, 6.61e-4, 1.62e-4, 4.03e-5 ];
    const perturbed = pins
        ? [ 9.34e-3, 3.41e-3, 1.24e-3, 4.26e-4, 1.59e-4 ]
        : [ 1.11e-2, 2.61e-3, 6.08e-4, 1.51e-4, 3.76e-5 ];
    const levels = [ 4, 8, 16, 32, 64, 128 ];
    const first = levels.map( ( m ) => discreteSolution( example, m, pins ? seed : 0, pins ) );
    const second = levels.map( ( m ) => discreteSolution( example, m, seed ) );
    const rows = levels.slice( 0, -1 ).map( ( m, i ) => {
        const [ x, dx ] = gridError( first[ i ], first[ i + 1 ] );
        const [ y, dy ] = gridError( second[ i ], second[ i + 1 ] );
        if ( !pins ) {
            const derivative = [ 0.72, 0.36, 0.179, 0.089, 0.0444 ];
            requireValue(
                printed( x, reference[ i ] ) && printed( dx, derivative[ i ] ),
                'Uniform mesh discrepancy',
            );
        }
        return [ m, x, reference[ i ], y, perturbed[ i ], dx, dy ];
    } );
    const order = ( index ) => log2( rows[ 0 ][ index ] / rows[ 4 ][ index ] ) / 4;
    const p = order( 1 ),
        q = order( 3 );
    requireValue(
        abs( p - 2 ) < 0.2 && ( pins ? p > q && rows[ 4 ][ 1 ] < rows[ 4 ][ 3 ] : abs( q - 2 ) < 0.2 ),
        'Refinement trend',
    );
    const base = pins ? 'Pinned' : 'Uniform';
    return {
        inputs:
            'δ = 0.4 · jitter ≤ 0.1h · seed ' +
            seed +
            ( pins ? ' · b(x) = exp(x)' : ' · b(x) = 0.01 exp(6x)' ),
        headline:
            'L² orders over four refinements · ' +
            base.toLowerCase() +
            ' ' +
            p.toFixed( 3 ) +
            ' · perturbed ' +
            q.toFixed( 3 ),
        method:
            ( pins
                ? 'Compare the same random offsets with and without pinning the two nodes at 0.4 and 0.6. '
                : 'The tent kernel vanishes at the horizon. The uniform-grid L² and derivative errors agree with all ten printed values in Table 6. ' ) +
            'Compute differences between consecutive levels h and h/2 by integrating over their merged knots. The paper does not specify its random draws.',
        columns: [
            'δ/h',
            base + ' L²',
            'Paper L²',
            'Jittered L²',
            'Paper jittered',
            base + ' derivative',
            'Jittered derivative',
        ],
        rows,
        plot: {
            x: 'δ/h',
            y: 'L² error',
            labels: [ base, 'Perturbed' ],
            logX: true,
            logY: true,
            points: rows.map( ( r ) => [ r[ 0 ], r[ 1 ], r[ 3 ] ] ),
        },
    };
}

// Gauss–Legendre nodes and weights on [0,1].
function legendre( n ) {
    const nodes = [];
    for ( let i = 0; i < n; ++i ) {
        let x = cos( ( PI * ( i + 0.75 ) ) / ( n + 0.5 ) );
        let d;
        for ( let k = 0; k < 20; ++k ) {
            let a = 1,
                b = x;
            for ( let j = 2; j <= n; ++j ) {
                const c = ( ( 2 * j - 1 ) * x * b - ( j - 1 ) * a ) / j;
                a = b;
                b = c;
            }
            d = ( n * ( a - x * b ) ) / ( 1 - x * x );
            if ( abs( b / d ) < 2e-16 ) break;
            x -= b / d;
        }
        nodes.push( [ ( 1 - x ) / 2, 1 / ( ( 1 - x * x ) * d ** 2 ) ] );
    }
    return nodes;
}

// N9, equation (3.9). r = z^10 cancels the fractional radial powers
// for all six exponents in Fig. 3.1, including beta = -1.2.
const symbols = [
    [ 2, -2 ],
    [ 2, -1.5 ],
    [ 2, -1.2 ],
    [ 3, -2.5 ],
    [ 3, -2 ],
    [ 3, -1.5 ],
];
function multipliers( n ) {
    const circle = legendre( n / 2 ).map( ( [ x, w ] ) => {
        const t = cos( ( PI * x ) / 2 );
        return [ t, 2 * PI * w * t ];
    } );
    const radial = legendre( n ).map( ( [ z, w ] ) => [
        z ** 10,
        symbols.map( ( [ , beta ] ) => 10 * w * z ** ( -10 * beta - 1 ) ),
    ] );
    function sphere( t ) {
        if ( t < 0.01 ) return 4 * PI * t * ( 1 / 3 - t ** 2 / 30 + t ** 4 / 840 );
        return ( 4 * PI * ( sin( t ) - t * cos( t ) ) ) / ( t * t );
    }
    return ( frequency ) => {
        const values = [ 0, 0, 0, 0, 0, 0 ];
        for ( const [ r, weights ] of radial ) {
            let two = 0;
            const t = frequency * r;
            for ( const [ point, weight ] of circle ) two += weight * sin( t * point );
            const three = sphere( t );
            for ( let i = 0; i < 6; ++i ) values[ i ] += weights[ i ] * ( i < 3 ? two : three );
        }
        return values;
    };
}

function gradientTest( alternate ) {
    const steps = alternate ? 600 : 300;
    const coarse = multipliers( alternate ? 96 : 64 ),
        fine = multipliers( alternate ? 128 : 96 );
    let distance = 0;
    const points = [];
    for ( let i = 0; i <= steps; ++i ) {
        const t = ( 30 * i ) / steps;
        const x = coarse( t ),
            y = fine( t );
        for ( let j = 0; j < 6; ++j ) distance = max( distance, abs( x[ j ] - y[ j ] ) );
        points.push( [ t, ...y ] );
    }
    requireValue( distance < 1e-8, 'Unstable radial quadrature' );
    const rows = symbols.map( ( [ d, beta ], j ) => {
        const values = points.map( ( p ) => p[ j + 1 ] );
        const next = values.findIndex( ( b ) => b < 0 );
        const lowest = min( ...values.slice( 1 ) );
        requireValue( next > 1 === ( j === 0 || j === 3 ), 'Symbol sign disagreement' );
        if ( next < 0 ) return [ d, beta, lowest, null, null, null ];
        const left = points[ next - 1 ][ 0 ],
            right = points[ next ][ 0 ];
        let lo = left,
            hi = right;
        requireValue( values[ next - 1 ] > 0 && values[ next ] < 0, 'Invalid bracket' );
        for ( let k = 0; k < 32; ++k ) {
            const mid = ( lo + hi ) / 2;
            if ( fine( mid )[ j ] > 0 ) lo = mid;
            else hi = mid;
        }
        return [ d, beta, lowest, left, right, ( lo + hi ) / 2 ];
    } );
    return {
        inputs: 'δ = 1 · ' + ( steps + 1 ) + ' frequencies per curve · 0 ≤ |ξ| ≤ 30',
        headline:
            'Sign changes near ' +
            rows[ 0 ][ 5 ].toFixed( 4 ) +
            ' in 2D and ' +
            rows[ 3 ][ 5 ].toFixed( 4 ) +
            ' in 3D',
        method:
            'Evaluate (3.9) by Gauss–Legendre quadrature with r = z¹⁰, then bisect the first observed sign change. The two quadrature orders differ by at most ' +
            distance.toExponential( 2 ) +
            ' on the grid. A dash means no crossing was sampled. Behavior between samples remains open.',
        columns: [ 'Dimension', 'β', 'Min, |ξ| > 0', 'Left', 'Right', 'Zero ≈' ],
        rows,
        plot: { x: '|ξ|', y: 'b₁', labels: symbols.map( ( [ d, beta ] ) => d + 'D · ' + beta ), points },
    };
}

// S15, Fig. 2. With t = x - π the sign function has odd sine modes
// 4/(πk). Its discontinuous contribution to u is exactly sign(t)/C.
function jumpStudy( alternate ) {
    const horizon = 0.5;
    const mass = 6 / horizon ** 2;
    const cutoff = alternate ? 127 : 63;
    const reference = 8191;
    const tail = 4 / ( PI * mass * ( horizon - 1 / ( reference + 1 ) ) * reference );
    const modes = [];
    for ( let k = 1; k <= reference; k += 2 ) {
        const lambda = mass * ( 1 - sin( k * horizon ) / ( k * horizon ) );
        const source = 4 / ( PI * k );
        modes.push( [ k, source / lambda, source * ( 1 / lambda - 1 / mass ) ] );
    }
    const points = [],
        rows = [];
    let raw = 0,
        split = 0,
        overshoot = 0;
    for ( let i = -100; i <= 100; ++i ) {
        const t = ( i * PI ) / ( 25 * ( cutoff + 1 ) );
        let direct = 0,
            corrected = Math.sign( t ) / mass,
            target = corrected;
        for ( const [ k, a, b ] of modes ) {
            const value = sin( k * t );
            if ( k <= cutoff ) {
                direct += a * value;
                corrected += b * value;
            }
            target += b * value;
        }
        points.push( [ t, direct, corrected, target ] );
        if ( i > 0 ) {
            raw = max( raw, abs( direct - target ) );
            split = max( split, abs( corrected - target ) );
            overshoot = max( overshoot, direct - target );
            if ( [ 1, 5, 10, 25, 40, 50, 75, 100 ].includes( i ) )
                rows.push( [ t, direct, corrected, target, direct - target, corrected - target ] );
        }
    }
    requireValue(
        overshoot > 0.1 / mass + tail && raw - tail > 100 * ( split + tail ),
        'Jump comparison',
    );
    return {
        inputs: 'δ = 0.5 · |k| ≤ ' + cutoff + ' · periodic sign forcing · reference cutoff 8191',
        headline:
            'Peak sampled error falls from ' +
            raw.toExponential( 2 ) +
            ' to ' +
            split.toExponential( 2 ),
        method:
            'Keep the jump sign(x − π)/C exactly, then sum the smoother sine series with C = 6/δ². Compare both truncations with a much longer split sum. Its omitted tail is bounded by ' +
            ( tail * 1.001 ).toPrecision( 4 ) +
            ' using the sum of k⁻². The table shows the right side. The solution is odd about π.',
        columns: [ 'x − π', 'Direct', 'Split', 'Reference', 'Direct − ref.', 'Split − ref.' ],
        rows,
        plot: { x: 'x − π', y: 'u', labels: [ 'Direct', 'Split', 'Reference' ], jump: true, points },
    };
}

// N12, (41), (42), (46)–(49) and (58), h = 1. The disk is tiled by the
// center square and four copies each of the axial and diagonal intersections.
function intersectionStudy( alternate ) {
    const n = alternate ? 3200 : 800;
    const points = [],
        rows = new Array( 4 );
    for ( let i = 1; i <= n; i++ ) {
        const r = 1 / sqrt( 2 ) + ( ( 1.5 - 1 / sqrt( 2 ) ) * i ) / n;
        const axial = ( sqrt( 4 * r * r - 1 ) - 2 ) / 4 + r * r * Math.asin( 0.5 / r );
        const diag = ( PI * r * r - 1 ) / 4 - axial;
        const cut = sqrt( r * r - 0.25 ) - 0.5;
        const chord = sqrt( 2 ) * cut;
        const segment =
            r * r * Math.asin( chord / ( 2 * r ) ) - ( chord / 2 ) * sqrt( r * r - chord ** 2 / 4 );
        requireValue( abs( diag - cut ** 2 / 2 - segment ) < 2e-14, 'Area identity' );
        const point = [ r ];
        for ( let alpha = 0; alpha < 4; ++alpha ) {
            const m = ( 2 * PI * r ** ( 4 - alpha ) ) / ( 4 - alpha );
            const l = ( 4 * axial ) / m;
            const d = ( 8 * diag ) / ( sqrt( 2 ) ** alpha * m );
            const sum = l + d;
            const residuals = [ sum - 1, 2 * d - 1, 2 * l - sum ** 2, 2 * d - sum ** 2 ];
            const distance = max( ...residuals.map( abs ) );
            if ( !rows[ alpha ] || distance < rows[ alpha ][ 2 ] )
                rows[ alpha ] = [ alpha, r, distance, ...residuals ];
            // Keep the unrounded residual for the minimizer and all checks.
            // Chart samples omit platform-dependent last bits of the area calculation.
            point.push( Number( distance.toPrecision( 12 ) ) );
        }
        points.push( point );
    }
    const minimum = min( ...rows.map( ( r ) => r[ 2 ] ) );
    requireValue( minimum > 1e-5, 'Possible simultaneous match' );
    return {
        inputs: 'h = 1 · ' + n + ' ratios per exponent · 1/√2 < δ/h ≤ 1.5',
        headline: 'Smallest sampled maximum residual · ' + minimum.toPrecision( 4 ),
        method: 'Use the disk intersection areas and analytical weighted volume. For each exponent, keep the ratio minimizing the largest absolute residual of (46)–(49). The last four columns are signed residuals there. Only the plotted residuals are rounded to 12 significant digits. The grid alone cannot exclude intermediate ratios.',
        columns: [ 'α', 'δ/h', 'Max |error|', '(46)', '(47)', '(48)', '(49)' ],
        rows,
        plot: {
            x: 'δ/h',
            y: 'Max |error|',
            labels: [ 'α = 0', 'α = 1', 'α = 2', 'α = 3' ],
            points,
            logY: true,
        },
    };
}

// T2, (3.2)–(3.7). Compare several horizons at one time step. Periodic data
// make the flux balance measurable without a boundary truncation term.
function fluxStudy( alternate ) {
    const n = 64,
        h = 1 / n,
        dt = 0.25 * h;
    const u = Array.from( { length: n }, ( _, i ) => 0.5 + 0.4 * sin( ( 2 * PI * i ) / n ) );
    const flux = ( a, b ) => 1.25 * a - 0.25 * b;
    const mass = ( values ) => h * values.reduce( ( a, b ) => a + b, 0 );
    const rows = [],
        points = [];
    for ( const ratio of [ 0.25, 0.5, 0.9, 1, 1.75, 2, 2.5, 4.25, 8 ] ) {
        const hops = max( 1, Math.floor( ratio ) );
        const primitive = ( x ) => ( alternate ? x * ( 2 - x ) : x );
        const weights = Array.from(
            { length: hops },
            ( _, j ) =>
                ( primitive( j + 1 === hops ? 1 : ( j + 1 ) / ratio ) - primitive( j / ratio ) ) /
                ( ( j + 1 ) * h ),
        );
        const moment = weights.reduce( ( s, w, j ) => s + h * ( j + 1 ) * w, 0 );
        let difference = 0;
        const next = u.map( ( v, i ) => {
            const local = v - ( dt / h ) * ( flux( v, u[ ( i + 1 ) % n ] ) - flux( u[ ( i + n - 1 ) % n ], v ) );
            const value = weights.reduce(
                ( acc, w, j ) =>
                    acc - dt * w * ( flux( v, u[ ( i + j + 1 ) % n ] ) - flux( u[ ( i + n - j - 1 ) % n ], v ) ),
                v,
            );
            difference = max( difference, abs( local - value ) );
            return value;
        } );
        const drift = abs( mass( next ) - mass( u ) );
        requireValue(
            abs( moment - 1 ) < 1e-14 &&
                drift < 1e-14 &&
                ( hops === 1 ? difference < 1e-14 : difference > 0 ),
            'Flux check',
        );
        points.push( [ ratio, difference ] );
        rows.push( [ ratio, hops, moment, drift, difference ] );
    }
    return {
        inputs:
            '64 periodic cells · Δt = Δx/4 · ' + ( alternate ? 'tapered' : 'constant' ) + ' kernel',
        headline: 'All nine runs conserve mass to roundoff',
        method: 'Integrate a unit-mass kernel in each offset cell and fold the last remainder into the outer weight. Use the monotone flux 1.25a − 0.25b. Compare a single step with the nearest-neighbor update on sine data. Only one offset remains below two spacings.',
        columns: [ 'δ/Δx', 'Offsets', 'Moment', '|Mass drift|', 'Max |difference|' ],
        rows,
        plot: {
            x: 'δ/Δx',
            y: 'Max |difference|',
            labels: [ 'Difference from local update' ],
            points,
        },
    };
}

// N15, (5.1). For s > 1/2 a constant multiple of the energy inner product
// is the pairing of u' and v' against |x-y|^(1-2s) on (-1,1)². This follows
// by integrating the form of zero extensions by parts. The constant cancels
// in the relative error. Derivatives of zero-trace P1 functions are precisely
// the piecewise constants of integral zero on this uniform partition.
function fractionalError( s, n, quadrature ) {
    const a = 2 - 2 * s,
        h = 2 / n;
    const entries = [];
    for ( let j = 0; j < n; ++j ) {
        const b = 1 + a;
        entries.push( ( h ** b * ( ( j + 1 ) ** b - 2 * j ** b + abs( j - 1 ) ** b ) ) / ( a * b ) );
    }
    const gram = matrix( n );
    for ( let i = 0; i < n; ++i ) for ( let j = 0; j < n; ++j ) gram[ i ][ j ] = entries[ abs( i - j ) ];
    const primitives = [];
    for ( let j = 0; j <= n; ++j ) {
        const y = -1 + j * h;
        let sum = 0;
        // Integrate the two signed powers centered at y separately,
        // with distance from y proportional to z^5.
        for ( const [ z, w ] of quadrature ) {
            const right = ( 1 - y ) ** ( 1 + a ) * cos( PI * ( y + ( 1 - y ) * z ** 5 ) );
            const left = ( 1 + y ) ** ( 1 + a ) * cos( PI * ( y - ( 1 + y ) * z ** 5 ) );
            sum += w * z ** ( 5 * a + 4 ) * ( right - left );
        }
        primitives.push( ( 5 * PI * sum ) / a );
    }
    const rhs = Array.from( { length: n }, ( _, i ) => primitives[ i ] - primitives[ i + 1 ] );
    const v = solve( gram, rhs ),
        correction = solve(
            gram,
            rhs.map( () => 1 ),
        );
    const total = ( x ) => x.reduce( ( a, b ) => a + b, 0 );
    const lambda = total( v ) / total( correction );
    const slope = v.map( ( value, i ) => value - lambda * correction[ i ] );
    requireValue( abs( h * total( slope ) ) < 1e-11, 'Zero trace constraint' );
    const projection = rhs.reduce( ( sum, val, i ) => sum + val * slope[ i ], 0 );
    // Correlate π cos(πx) and its translate, then set r = 2 z^5.
    let energy = 0;
    for ( const [ z, w ] of quadrature ) {
        const r = 2 * z ** 5;
        energy +=
            5 *
            2 ** a *
            PI ** 2 *
            w *
            z ** ( 5 * a - 1 ) *
            ( ( 2 - r ) * cos( PI * r ) - sin( PI * r ) / PI );
    }
    requireValue( projection > 0 && energy > projection, 'Energy orthogonality' );
    return sqrt( ( energy - projection ) / energy );
}

function sineStudy( alternate ) {
    const levels = alternate ? [ 16, 32, 64, 128, 256 ] : [ 8, 16, 32, 64, 128 ];
    const high = legendre( 64 ),
        low = legendre( 40 );
    const orders = [ 0.6, 0.7, 0.8, 0.9 ];
    const paper = [ 1.4028, 1.2993, 1.2002, 1.1002 ];
    const points = levels.map( ( n ) => [ n ] );
    const rows = orders.map( ( s, j ) => {
        const errors = levels.map( ( n, i ) => {
            const e = fractionalError( s, n, high );
            const check = fractionalError( s, n, low );
            requireValue( abs( e - check ) < e * 2e-6, 'Quadrature sensitivity' );
            points[ i ].push( e );
            return e;
        } );
        const rate = log2( errors[ 3 ] / errors[ 4 ] );
        requireValue(
            abs( rate - ( 2 - s ) ) < 0.015 && abs( rate - paper[ j ] ) < 0.015,
            'Energy rate comparison',
        );
        return [ s, rate, 2 - s, paper[ j ], errors[ 3 ], errors[ 4 ] ];
    } );
    return {
        inputs:
            'P1 on (−1, 1) · sin(πx) with zero exterior · ' +
            levels[ 0 ] +
            ' to ' +
            levels[ 4 ] +
            ' cells',
        headline: 'All four observed orders are within 0.015 of Table 2',
        method: 'Project the exact derivative onto cell constants with zero mean in the |x−y|¹⁻²ˢ inner product. Integrate cell pairs analytically. Compare 40- and 64-point quadrature for the sine data. The final two meshes give the displayed order. The original mesh sequence is unspecified.',
        columns: [ 's', 'Order', '2 − s', 'Paper', 'Error · ' + levels[ 3 ], 'Error · ' + levels[ 4 ] ],
        rows,
        plot: {
            x: 'Cells',
            y: 'Relative energy error',
            labels: orders.map( ( s ) => 's = ' + s ),
            logX: true,
            logY: true,
            points,
        },
    };
}

// Tao, Tian and Du, §5.4, Figure 1. The first-cell value fixes the
// Neumann constant. It is inferred from the drawing. A second run
// matches the mean of the target polynomial instead.
function fixedRatio( alternate ) {
    const levels = [ 16, 32, 1024 ];
    const target = ( x ) => x ** 2 * ( 1 - x ) ** 2;
    const slope = ( x ) => 2 * x * ( 1 - x ) * ( 1 - 2 * x );
    const profiles = [];
    const rows = levels.map( ( n ) => {
        const h = 1 / n,
            stiffness = 3 / ( 2 * h );
        const load = Array.from( { length: n }, ( _, i ) => slope( i * h ) - slope( ( i + 1 ) * h ) );
        const values = [ 0 ];
        let flux = 0;
        for ( let i = 0; i < n - 1; i++ ) {
            flux += load[ i ];
            values.push( values[ i ] - flux / stiffness );
        }
        requireValue( abs( flux + load[ n - 1 ] ) <= 1e-13, 'Neumann compatibility' );
        const mean = ( v ) => v.reduce( ( a, b ) => a + b, 0 ) * h;
        const shift = alternate ? 1 / 30 - mean( values ) : 0;
        const result = values.map( ( v ) => v + shift );
        requireValue( !alternate || abs( mean( result ) - 1 / 30 ) < 1e-13, 'Mean constraint' );
        let residual = 0,
            error = 0;
        for ( let i = 0; i < n; i++ ) {
            const x = ( i + 0.5 ) * h;
            const closed =
                ( 2 / 3 ) * target( x ) - ( h ** 2 / 3 ) * ( x - 0.5 ) ** 2 - h ** 2 / 12 + h ** 4 / 24;
            const row =
                stiffness * ( 2 * result[ i ] - result[ max( i - 1, 0 ) ] - result[ min( i + 1, n - 1 ) ] );
            residual = max( residual, abs( row - load[ i ] ) );
            error = max( error, abs( result[ i ] - closed - shift ) );
        }
        const peak = max( ...result );
        requireValue( residual < 1e-11 && error < 1e-13, 'Cell residual or closed form' );
        requireValue( abs( peak - shift - ( 1 / 24 - ( h * h ) / 6 ) ) < 1e-13, 'Peak identity' );
        profiles.push( result );
        return [ n, shift, peak, 1 / 16 - peak, residual, error ];
    } );
    // Include all plotted centers. Linear segments guide the eye between them.
    const grid = new Set( [ 0, 1 ] );
    for ( const n of levels ) for ( let i = 0; i < n; i++ ) grid.add( ( i + 0.5 ) / n );
    function sample( a, x ) {
        const u = max( 0, min( a.length - 1, x * a.length - 0.5 ) );
        const i = Math.floor( u );
        return a[ i ] + ( u - i ) * ( a[ min( i + 1, a.length - 1 ) ] - a[ i ] );
    }
    return {
        inputs:
            'δ = h = 1/N · 16, 32 and 1,024 cells · ' +
            ( alternate ? 'mean fixed at 1/30' : 'first cell fixed at zero' ),
        headline: alternate
            ? 'Matching the mean still leaves a different curve'
            : 'The peak tends to 1/24, below the local peak of 1/16',
        method: 'Use the constant kernel. The reflected correction integrates to zero on each cell. Neighboring cell pairs have stiffness 3/(2h). Sum the loads u′(ih) − u′((i+1)h) and solve for each jump. Check every row against its load and every midpoint against the closed form. Lines connect the cell centers. The first-cell offset was inferred from Figure 1. The PDF comparison is separate from this rerun.',
        columns: [ 'Cells', 'Offset', 'Peak', 'Peak gap', 'Max residual', 'Formula error' ],
        rows,
        plot: {
            x: 'x',
            y: 'Value',
            labels: [ 'Local target', ...levels.map( ( n ) => 'N = ' + n ) ],
            points: Array.from( grid )
                .sort( ( a, b ) => a - b )
                .map( ( x ) => [ x, target( x ), ...profiles.map( ( a ) => sample( a, x ) ) ] ),
        },
    };
}

// M1, §5.1. Translate both axes by a quarter period of sin(πx).
// In the shifted grid the input is cosine-cosine. All iterates are
// even in each axis, so a weighted cosine transform represents the full
// periodic grid, including its Nyquist modes. Cubes are evaluated on the grid.
function* temporalTrial( n, epsilon2, ratio ) {
    const m = n / 2 + 1;
    const size = m * m;
    const h = 2 / n;
    const delta2 = epsilon2 * ratio;
    const buf = () => new Float64Array( size );
    const basis = buf(),
        scratch = buf(),
        initial = buf(),
        symbol = buf(),
        wave = buf();
    const gm = new Float64Array( m );
    const multiplicity = ( j ) => ( j === 0 || j === m - 1 ? 1 : 2 );
    for ( let k = 0; k < m; k++ ) {
        for ( let i = 0; i < m; i++ ) {
            const phase = cos( ( 2 * PI * k * i ) / n );
            basis[ k * m + i ] = ( phase * multiplicity( i ) ) / sqrt( n );
            gm[ k ] += h * multiplicity( i ) * exp( -( ( h * i ) ** 2 ) / delta2 ) * phase;
        }
    }
    for ( let k = 0; k < m; k++ ) {
        for ( let l = 0; l < m; l++ ) {
            const p = k * m + l;
            wave[ p ] = PI * PI * ( k * k + l * l );
            symbol[ p ] = ( ( 4 * epsilon2 ) / ( PI * delta2 ** 2 ) ) * ( gm[ 0 ] ** 2 - gm[ k ] * gm[ l ] );
            initial[ p ] = 0.1 + 0.5 * cos( ( 2 * PI * k ) / n ) * cos( ( 2 * PI * l ) / n );
        }
    }
    function pass( src, dst ) {
        for ( let i = 0; i < m; i++ ) {
            for ( let j = 0; j < m; j++ ) {
                let sum = 0;
                for ( let k = 0; k < m; k++ ) sum += src[ i * m + k ] * basis[ j * m + k ];
                dst[ j * m + i ] = sum;
            }
        }
    }
    function both( a ) {
        pass( a, scratch );
        pass( scratch, a );
    }
    both( initial );
    const seed = initial.slice();
    both( seed );
    for ( let i = 0; i < m; i++ )
        for ( let j = 0; j < m; j++ ) {
            const x = 0.1 + 0.5 * cos( ( 2 * PI * i ) / n ) * cos( ( 2 * PI * j ) / n );
            requireValue( abs( seed[ i * m + j ] - x ) < 1e-12, 'Cosine transform round trip' );
        }
    let massError = 0;
    function* solution( count, second ) {
        const dt = 0.05 / count;
        const value = initial.slice(),
            old = buf(),
            nonlinear = buf(),
            previous = buf();
        const v = buf(),
            b = buf(),
            g = buf(),
            d = buf();
        for ( let i = 0; i < size; i++ ) {
            const tau = dt * wave[ i ];
            const c = symbol[ i ] + ( second ? 3 : 2 );
            const den = 1 + tau * c * ( second ? 0.75 : 1 );
            v[ i ] = 1 / den;
            b[ i ] = -tau / den;
            g[ i ] = ( -0.25 * tau * c ) / den;
            d[ i ] = 1 / ( 1 + tau * ( symbol[ i ] + 2 ) );
        }
        for ( let t = 0; t < count; t++ ) {
            if ( t % 64 === 0 ) yield;
            nonlinear.set( value );
            both( nonlinear );
            for ( let i = 0; i < size; i++ )
                nonlinear[ i ] = nonlinear[ i ] * nonlinear[ i ] * nonlinear[ i ];
            both( nonlinear );
            for ( let i = 0; i < size; i++ ) {
                const current = value[ i ];
                const rhs = nonlinear[ i ] - ( second ? 4 : 3 ) * current;
                if ( second && t === 0 ) {
                    value[ i ] = d[ i ] * ( current - dt * wave[ i ] * ( nonlinear[ i ] - 3 * current ) );
                } else {
                    value[ i ] =
                        v[ i ] * current + b[ i ] * ( second ? 1.5 * rhs - 0.5 * previous[ i ] : rhs );
                    if ( second ) value[ i ] += g[ i ] * old[ i ];
                }
                old[ i ] = current;
                previous[ i ] = rhs;
            }
        }
        massError = max( massError, abs( value[ 0 ] / n - 0.1 ) );
        both( value );
        return value;
    }
    const benchmark = yield* solution( 12800, true );
    function error( approximation ) {
        let square = 0;
        for ( let i = 0; i < m; i++ )
            for ( let j = 0; j < m; j++ ) {
                const p = i * m + j;
                square +=
                    multiplicity( i ) * multiplicity( j ) * ( approximation[ p ] - benchmark[ p ] ) ** 2;
            }
        return h * sqrt( square );
    }
    const series = [];
    for ( let k = 0; k <= 8; k++ ) {
        const count = 10 * 2 ** k;
        const first = yield* solution( count, false );
        const second = yield* solution( count, true );
        series.push( [ error( first ), error( second ) ] );
    }
    requireValue(
        series.every( ( row ) => row.every( ( x ) => Number.isFinite( x ) && x > 0 ) ) && massError < 1e-12,
        'Temporal errors or mass conservation',
    );
    function order( column ) {
        // Regression on the five finest levels. The centered sum of
        // squares of the level indices is 10.
        const slope = series
            .slice( 4 )
            .reduce( ( sum, row, j ) => sum - ( ( j - 2 ) * log2( row[ column ] ) ) / 10, 0 );
        return Number( slope.toFixed( 5 ) );
    }
    return {
        series,
        row: [ epsilon2, ratio, series[ 8 ][ 0 ], order( 0 ), series[ 8 ][ 1 ], order( 1 ), massError ],
    };
}

function* temporalStudy( alternate ) {
    const n = alternate ? 16 : 24;
    const trials = [];
    for ( const e of [ 0.1, 0.01 ] )
        for ( const r of [ 1, 2, 4 ] ) trials.push( yield* temporalTrial( n, e, r ) );
    const rows = trials.map( ( t ) => t.row );
    requireValue(
        rows.every( ( r ) => r[ 3 ] > 0.8 && r[ 3 ] < 1.1 && r[ 5 ] > 1.9 && r[ 5 ] < 2.1 ),
        'Observed temporal orders',
    );
    const points = Array.from( { length: 9 }, ( _, i ) => {
        const out = [ 0.005 / 2 ** ( 8 - i ) ];
        for ( const col of [ 0, 1 ] ) {
            const terms = trials.map( ( t ) => t.series[ 8 - i ][ col ] );
            out.push( min( ...terms ), max( ...terms ) );
        }
        return out;
    } );
    return {
        inputs: 'N = ' + n + ' per axis · T = 0.05 · 6 parameter pairs · 9 time steps',
        headline:
            'SSI1 and SSI2 approach first and second order on a reduced ' + n + ' × ' + n + ' grid',
        method: 'Use (3.3) with the Gaussian (5.1), the spectral Laplacian from §3.1 and a quarter-period shift of the sinusoidal data. SSI1 uses A = 2, including the first step of SSI2. Subsequent SSI2 steps use A = 3. Compare each grid solution to 12,800 SSI2 steps. The curves bound the errors across all six cases. The table gives errors at 2,560 steps and log–log slopes fitted over 160 to 2,560 steps. Slopes are rounded to five decimal places.',
        columns: [ 'ε²', 'δ²/ε²', 'SSI1 L²', 'SSI1 slope', 'SSI2 L²', 'SSI2 slope', 'Mean drift' ],
        rows,
        plot: {
            x: 'Time step',
            y: 'Discrete L² error',
            labels: [ 'SSI1 min', 'SSI1 max', 'SSI2 min', 'SSI2 max' ],
            logX: true,
            logY: true,
            points,
        },
    };
}

// The browser uses the same pure implementation as the downloadable file.
const cases = {
    'N3-figure-1@1': fixedRatio,
    'N7-result-5@1': tableOne,
    'N7-result-6@1': ( a ) => meshComparison( 2, a ),
    'N7-result-7@1': ( a ) => meshComparison( 3, a ),
    'N9-result-7@1': gradientTest,
    'S15-result-7@1': jumpStudy,
    'N12-result-5@1': intersectionStudy,
    'T2-result-3@1': fluxStudy,
    'N15-result-7@1': sineStudy,
    'M1-result-7@1': temporalStudy,
};
export function* studySteps( claimId, alternate = false ) {
    requireValue(
        Object.hasOwn( cases, claimId ) && typeof alternate === 'boolean',
        'Unknown numerical case',
    );
    const solveCase = cases[ claimId ];
    const study = solveCase === temporalStudy ? yield* solveCase( alternate ) : solveCase( alternate );
    requireValue(
        study.rows.every(
            ( row ) =>
                row.length === study.columns.length &&
                row.every( ( val ) => val === null || Number.isFinite( val ) ),
        ),
        'Invalid table',
    );
    requireValue(
        study.plot.points.length > 1 &&
            study.plot.points.every(
                ( pt, i, a ) =>
                    pt.length === study.plot.labels.length + 1 &&
                    pt.every( Number.isFinite ) &&
                    ( !i || pt[ 0 ] > a[ i - 1 ][ 0 ] ) &&
                    ( !study.plot.logX || pt[ 0 ] > 0 ) &&
                    ( !study.plot.logY || pt.slice( 1 ).every( ( v ) => v > 0 ) ),
            ),
        'Invalid curve',
    );
    return { claimId, alternate, ...study };
}

export function runStudy( claimId, alternate = false ) {
    const items = studySteps( claimId, alternate );
    let step = items.next();
    while ( !step.done ) step = items.next();
    return step.value;
}
