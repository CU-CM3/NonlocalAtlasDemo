import { rich, escapeText } from './reading.js';

const horizons = [ 0.25, 0.125, 0.0625, 0.03125, 0.015625, 0.0078125 ];
export const pointCounts = [ 4, 8, 16, 32 ];
const sine = ( x ) => Math.sin( Math.PI * x );

// Interior stencil derived from equations (24) and (27) of N3.
export function stencil( delta, points, evaluate, x = 0.5, corrected = true ) {
    if ( !( delta > 0 && delta <= 0.25 ) || !Number.isInteger( points ) || points < 1 || points > 2048 ) {
        throw new Error( 'Invalid experiment parameters' );
    }
    const step = delta / points;
    const density = 3 / ( 2 * delta ** 3 );
    let integral = 0;
    let secondMoment = 0;
    for ( let index = 0; index < points; index++ ) {
        const offset = ( index + 0.5 ) * step;
        const difference = evaluate( x + offset ) + evaluate( x - offset ) - 2 * evaluate( x );
        integral += -2 * density * step * difference;
        secondMoment += 2 * density * step * offset * offset;
    }
    return corrected ? integral / secondMoment : integral;
}

export function experimentRows( points = 8, corrected = true ) {
    const rows = [];
    for ( const delta of horizons ) {
        const value = stencil( delta, points, sine, 0.5, corrected );
        const error = Math.abs( value - Math.PI ** 2 );
        const previousError = rows.at( -1 )?.error;
        rows.push( {
            delta,
            m: points,
            value,
            continuum: ( 6 / delta ** 2 ) * ( 1 - Math.sin( Math.PI * delta ) / ( Math.PI * delta ) ),
            error,
            rate: previousError ? Math.log2( previousError / error ) : null,
        } );
    }
    return rows;
}

export function interiorRunScope( m ) {
    return {
        claimId: 'N3-interior-demo@1',
        origin: 'Browser calculation',
        recordedPointsPerSide: 8,
        usesRecordedParameters: m === 8,
        scopeNote:
            m === 8
                ? 'Recorded grid · 8 points per side'
                : 'Exploratory grid · The recorded run uses 8 points per side.',
    };
}

function downloadResults( document, m, corrected, rows ) {
    const data = JSON.stringify(
        {
            ...interiorRunScope( m ),
            model: 'Constant-kernel interior midpoint test',
            m,
            corrected,
            rows,
        },
        null,
        2,
    );
    const url = URL.createObjectURL( new Blob( [ data ], { type: 'application/json' } ) );
    const link = document.createElement( 'a' );
    link.href = url;
    link.download = 'nonlocal-interior-experiment.json';
    link.click();
    setTimeout( () => URL.revokeObjectURL( url ), 1000 );
}

export function mountExperiment( host, initial = {}, onChange = () => {}, prefix = '' ) {
    const id = ( name ) => escapeText( prefix + name );
    const model = rich(
        String.raw`Here $u(x) = \sin(\pi x)$, $x = 1/2$, and $\rho_\delta = \frac{3}{2\delta^3}$ for $|s| \leq \delta$.`,
    );
    const description = rich(
        String.raw`Fix the number of quadrature points per side and compare the interior operator with $-u''$. Change the method to see whether the error decreases or levels off.`,
    );
    const radius = rich( String.raw`$\delta$` );
    host.innerHTML = `<h3>Experiment: reduce the interaction radius</h3>
        <p>${description}</p>
        <label>Method
            <select id="${id( 'exp-method' )}" data-exp-control="exp-method">
                <option value="corrected">Second-moment correction</option>
                <option value="raw">Uncorrected midpoint rule</option>
            </select>
        </label>
        <label>Points per side
            <select id="${id( 'exp-m' )}" data-exp-control="exp-m">
                ${pointCounts.map( ( n ) => `<option>${n}</option>` ).join( '' )}
            </select>
        </label>
        <p class="exp-scope" role="status"></p>
        <div class="exp-table">
            <table>
                <caption class="sr-only">Interior operator error by interaction radius</caption>
                <thead><tr>
                    <th scope="col">Radius ${radius}</th><th scope="col">Absolute error</th><th scope="col">Observed order</th>
                </tr></thead>
                <tbody></tbody>
            </table>
        </div>
        <button type="button" id="${id( 'exp-download' )}" data-exp-control="exp-download">Download these results</button>
        <p class="deck-limit">${model} This experiment tests the interior operator only.
            The table reports the operator error at the specified point.
            The moment correction is specific to this implementation.</p>`;

    const method = host.querySelector( '[data-exp-control="exp-method"]' );
    const points = host.querySelector( '[data-exp-control="exp-m"]' );
    const body = host.querySelector( 'tbody' );
    method.value = initial.corrected === false ? 'raw' : 'corrected';
    points.value = String( pointCounts.includes( initial.m ) ? initial.m : 8 );
    let rows;
    function update( notify ) {
        const m = Number( points.value );
        const corrected = method.value === 'corrected';
        rows = experimentRows( m, corrected );
        host.querySelector( '.exp-scope' ).textContent = interiorRunScope( m ).scopeNote;
        const newRows = rows.map( ( { delta, error, rate } ) => {
            const row = host.ownerDocument.createElement( 'tr' );
            for ( const value of [
                delta,
                error.toExponential( 3 ),
                rate === null ? '—' : rate.toFixed( 2 ),
            ] ) {
                row.insertCell().textContent = value;
            }
            return row;
        } );
        body.replaceChildren( ...newRows );
        if ( notify ) onChange( { m, corrected } );
    }
    method.onchange = points.onchange = () => update( true );
    host.querySelector( '[data-exp-control="exp-download"]' ).onclick = () => {
        downloadResults(
            host.ownerDocument,
            Number( points.value ),
            method.value === 'corrected',
            rows,
        );
    };
    update( false );
}
