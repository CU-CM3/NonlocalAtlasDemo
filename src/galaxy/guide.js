import { matchesSection } from './atlas.js';
import { hasInteriorExperiment } from './interior.js';
import { reachablePapers } from './paths.js';
import { startingPartner, startingResult } from './resultLinks.js';

// Build examples from this map. A reduced paper selection can have no
// theorem, no numerical result, no joint source or no links at all.
export function guideExamples( atlas ) {
    const { sites, planets, links, network } = atlas;
    const origin = startingResult( network.rows );
    const experiment = sites.find( hasInteriorExperiment );
    const center =
        origin?.planet ||
        planets.get( experiment?.claim.paperId ) ||
        planets.get( links[ 0 ]?.from ) ||
        planets.values().next().value;
    const nearby = center?.sites || [];
    const choose = ( select ) => nearby.find( select ) || sites.find( select );

    const theorem = ( site ) => matchesSection( site, 'theorem' );
    const hall = ( site ) => site.section === 'theory' && !theorem( site );
    const dish = ( site ) => site.section === 'numerical';
    const buildings = [
        {
            label: 'T · Theorem record',
            shape: 'Tower',
            site: origin && theorem( origin.site ) ? origin.site : choose( theorem ),
        },
        {
            label: 'T · Other theory',
            shape: 'Hall',
            site: nearby.find( ( s ) => hall( s ) && s.status === 'fixed' ) || choose( hall ),
        },
        { label: 'N · Numerical', shape: 'Dish', site: experiment || choose( dish ) },
    ];
    for ( const item of buildings ) {
        if ( item.site ) item.planet = planets.get( item.site.claim.paperId );
    }

    const partner = startingPartner( origin );

    let path;
    if ( links.length ) {
        // A single search suffices. An isolated planet or a paper with
        // incoming links only cannot start a walk.
        const from = links.some( ( link ) => link.from === center.id ) ? center.id : links[ 0 ].from;
        for ( const [ to, { distance } ] of reachablePapers( links, from ) ) {
            if ( distance > ( path?.distance || 0 ) ) path = { from, to, distance };
        }
    }
    return { buildings, origin, partner, center, path, experiment };
}
