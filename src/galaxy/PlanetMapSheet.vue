<script setup>
import { countLabel, sections } from './atlas.js';
import { coordinateLabel } from './hemispheres.js';
import { hasInteriorExperiment } from './interior.js';
import BuildingIcon from './BuildingIcon.vue';
import HemisphereDisc from './HemisphereDisc.vue';

const { planet, maps, selection } = defineProps( {
    planet: Object,
    maps: Array,
    selection: Object,
} );

// Render a snapshot. Native text and inline SVG attributes keep the file
// readable outside the Atlas, including in browsers that block scripts.
const { sites, id, paper, name, system, checks } = planet;
const theory = sites.filter( ( s ) => s.section === 'theory' );
const experiments = sites.filter( ( s ) => s.section === 'numerical' );
const pair = selection && [ selection.from, selection.to ];
const experiment = sites.find( hasInteriorExperiment );
const description = sites
    .map( ( s ) => [ s.code, s.textTitle, s.statusLabel, 'v' + s.claim.version ].join( ' · ' ) )
    .join( '. ' );

function pin( site ) {
    for ( const { markers } of maps ) {
        const match = markers.find( ( m ) => m.site === site );
        if ( match ) return match;
    }
}

function note() {
    if ( !selection ) return 'Both maps show equal areas at the same scale.';
    const { direct, listed, section, shared } = selection.pair;
    if ( direct.length ) {
        if ( direct.length > 1 ) return 'Each record mentions the other.';
        const { from, to } = direct[ 0 ];
        return from.code + ' mentions ' + to.code + '.';
    }
    if ( listed ) return 'An Atlas link lists both results.';
    if ( section ) return 'Both results appear in Section ' + section + '.';
    if ( shared.length ) return 'Shared wording includes “' + shared[ 0 ].term + '”.';
    return 'The map found no match for this pair.';
}
const notes = [
    note(),
    maps[ 0 ].route?.rim && 'The white dots mark one crossing.',
    'Distance does not measure verification.',
    experiment && experiment.code + ' tests one interior point.',
    planet.hasAiReview && 'AI assessments are provisional.',
]
    .filter( Boolean )
    .join( ' ' );

function caption( text ) {
    // Break near the middle so a title does not leave one word on a line.
    const max = 54;
    const lines = [];
    while ( text.length > max ) {
        const target = text.length / Math.ceil( text.length / max );
        let end = -1;
        for ( const m of text.matchAll( /\s+/g ) ) {
            if ( m.index > max ) break;
            if ( end < 0 || Math.abs( target - m.index ) < Math.abs( target - end ) ) end = m.index;
        }
        if ( end < 0 ) break;
        lines.push( text.slice( 0, end ) );
        text = text.slice( end ).trimStart();
    }
    return [ ...lines, text ];
}

const groups = [ theory, experiments ].filter( ( list ) => list.length );
const cell = Math.min( 142, ( 1336 - 42 * ( groups.length - 1 ) ) / sites.length );
const left = ( 1440 - cell * sites.length - 42 * ( groups.length - 1 ) ) / 2;
const column = ( i ) => ( i ? left + theory.length * cell + 42 : left );
const statusCount = Math.min( checks.sectors.length, 4 );
const height = 1100 + 36 * Math.max( 0, Math.ceil( checks.sectors.length / 4 ) - 1 );
const statusY = ( i ) => 1024 + Math.floor( i / 4 ) * 36;
</script>

<template>
    <svg
        width="1440"
        :height="height"
        :viewBox="'0 0 1440 ' + height"
        role="img"
        lang="en"
        font-family="Arial, Helvetica, sans-serif"
        font-size="21"
        fill="#edf7ff"
    >
        <title>
            Nonlocal Atlas · {{ id }} · {{ name
            }}{{ pair ? ' · ' + pair[ 0 ].code + ' and ' + pair[ 1 ].code : '' }}
        </title>
        <desc>
            {{ paper.title }}. Equal-area maps of both hemispheres.
            {{
                pair
                    ? selection.pair.angle.toFixed( 1 ) + ' degrees between the selected buildings.'
                    : ''
            }}
            {{ description }}
        </desc>
        <defs>
            <radialGradient id="sky">
                <stop stop-color="#11324b" />
                <stop offset="1" stop-color="#061222" />
            </radialGradient>
        </defs>
        <rect width="1440" :height="height" fill="url(#sky)" />
        <g fill="#95e4ff">
            <g transform="translate(70 43) rotate(-35)">
                <circle r="11" fill="none" stroke="#95e4ff" stroke-width="2.3" />
                <ellipse rx="22" ry="5.5" fill="none" stroke="#95e4ff" stroke-width="2.1" />
                <circle cx="20" cy="2" r="3.4" />
            </g>
            <text x="107" y="51" font-size="21" font-weight="bold" letter-spacing="2">
                NONLOCAL ATLAS
            </text>
            <text x="1388" y="51" text-anchor="end">{{ system }} · {{ paper.year }}</text>
            <text x="52" y="110" font-weight="bold" font-size="45">
                {{ id }}
                <tspan dx="12" fill="#f5faff">{{ name }}</tspan>
            </text>
        </g>
        <g text-anchor="end" font-size="22">
            <text x="1388" y="106">
                <tspan font-weight="bold">T</tspan>
                · Theory {{ theory.length }}
                <tspan dx="25" font-weight="bold">N</tspan>
                · Experiments and methods {{ experiments.length }}
            </text>
        </g>
        <text x="52" y="153" fill="#c4daea" :font-size="paper.title.length > 118 ? 19 : 21">
            {{ paper.title }}
        </text>
        <path d="M52 178h1336M52 994h1336" stroke="#436079" />
        <g v-for="( map, i ) in maps" :key="i" :transform="'translate(' + ( 52 + 720 * i ) + ' 0)'">
            <text x="308" y="220" text-anchor="middle" font-size="24">
                <tspan font-weight="bold">{{ i ? 'Back · 180°' : 'Front · 0°' }}</tspan>
                <tspan fill="#b9cfe3" dx="14">
                    {{ countLabel( map.markers.length, 'building' ) }}
                </tspan>
            </text>
            <HemisphereDisc
                x="0"
                y="223"
                width="616"
                height="616"
                :face="map.face"
                :surface="planet.surface"
                :arc="map.route"
                :leaders="map.leaders"
                :labels="map.markers"
            />
        </g>
        <g text-anchor="middle">
            <path d="M720 280V438M720 622V780" stroke="#648eaa" stroke-dasharray="2 7" />
            <g transform="translate(720 471)" fill="#a5cfe4">
                <path d="M-9 14 0-9 9 14 0 9Z" />
                <text y="-18" font-size="18" font-weight="bold">North</text>
            </g>
            <text x="720" y="548" font-size="33" font-weight="bold" fill="#a8eaff">
                {{ pair ? selection.pair.angle.toFixed( 1 ) + '°' : sites.length }}
            </text>
            <text x="720" y="584" font-size="20" fill="#c8deed">
                {{
                    pair
                        ? pair.map( ( s ) => s.code ).join( ' · ' )
                        : sites.length === 1
                          ? 'building'
                          : 'buildings'
                }}
            </text>
        </g>
        <g v-if="pair" data-pair="">
            <g
                v-for="( s, i ) in pair"
                :key="s.code"
                :transform="'translate(' + ( 52 + i * 680 ) + ' 838)'"
            >
                <rect width="656" height="137" rx="12" fill="#0e253c" stroke="#45677f" />
                <g :color="s.signal.color" :fill="s.signal.color">
                    <BuildingIcon
                        x="11"
                        y="9"
                        width="55"
                        height="44"
                        :section="s.section"
                        :design="s.building.design"
                    />
                    <text x="78" y="38" font-size="21" font-weight="bold">
                        {{ s.signal.symbol }} {{ s.code }} ·
                        {{ s.building.label || sections[ s.section ] }}
                    </text>
                </g>
                <text x="638" y="37" text-anchor="end" font-size="18" fill="#c7dded">
                    {{ coordinateLabel( pin( s ) ) }} · v{{ s.claim.version }}
                </text>
                <text
                    v-for="( line, n ) in caption( s.textTitle )"
                    :key="n"
                    x="22"
                    :y="73 + n * 27"
                    font-size="19"
                >
                    {{ line }}
                </text>
            </g>
        </g>
        <g v-else>
            <g
                v-for="( group, i ) in groups"
                :key="i"
                :transform="'translate(' + column( i ) + ' 846)'"
            >
                <rect
                    :width="cell * group.length"
                    height="123"
                    rx="12"
                    fill="#0e253c"
                    stroke="#45677f"
                />
                <g
                    v-for="( s, n ) in group"
                    :key="s.code"
                    :transform="'translate(' + cell * ( n + 0.5 ) + ' 0)'"
                    :color="s.signal.color"
                    :data-building="s.code"
                >
                    <title>
                        {{ s.textTitle }} · {{ s.statusLabel }} · {{ coordinateLabel( pin( s ) ) }}
                    </title>
                    <BuildingIcon
                        :x="-Math.min( 36, cell * 0.44 )"
                        y="12"
                        :width="Math.min( 72, cell * 0.88 )"
                        height="58"
                        :section="s.section"
                        :design="s.building.design"
                    />
                    <text
                        text-anchor="middle"
                        y="98"
                        :font-size="cell < 68 ? 16 : 19"
                        font-weight="bold"
                        :fill="s.signal.color"
                    >
                        {{ s.signal.symbol }} {{ s.code }}
                    </text>
                </g>
            </g>
        </g>
        <g text-anchor="middle">
            <text
                v-for="( group, i ) in checks.sectors"
                :key="group.key"
                :x="52 + ( 1336 * ( ( i % 4 ) + 0.5 ) ) / statusCount"
                :y="statusY( i )"
                font-size="21"
                :fill="group.signal.color"
                :data-key="group.key"
            >
                <tspan font-weight="bold">{{ group.signal.symbol }} {{ group.n }}</tspan>
                <tspan dx="5">{{ group.label }}</tspan>
            </text>
            <text x="720" :y="height - 31" :font-size="notes.length > 143 ? 16 : 19" fill="#bfd4e7">
                {{ notes }}
            </text>
        </g>
    </svg>
</template>
