<script setup>
import { computed } from 'vue';
import { confidenceExplanations } from '../contributions.js';
import { downloadJson } from '../download.js';
import { relationTypes } from '../paper-relations.js';
import { breakdown, countLabel, lanes } from './atlas.js';
import { guideExamples } from './guide.js';
import { mapRecords } from './mapRecords.js';
import { sharedTopics } from './topics.js';
import { resultGraph } from './resultPaths.js';
import {
    checkPath,
    comparePath,
    flyPath,
    linkedPath,
    mapPath,
    mentionPath,
    neighborPath,
    planPath,
    planetPath,
    resultPathHref,
    savedPath,
    topicPath,
    tracePath,
    yearPath,
} from './location.js';
import BuildingIcon from './BuildingIcon.vue';
import BuildingTypes from './BuildingTypes.vue';
import MapIcon from './MapIcon.vue';

const { atlas } = defineProps( { atlas: Object } );
const emit = defineEmits( [ 'visit' ] );
const examples = computed( () => guideExamples( atlas ) );
const topics = computed( () => sharedTopics( atlas ).options );
const hasPath = computed( () => !!resultGraph( atlas ).first );
const checks = computed( () => breakdown( atlas.sites ) );
const comparison = computed( () => {
    const { origin, partner } = examples.value;
    if ( !partner ) return;
    return comparePath( origin.planet.id, partner.planet.id, [ origin.site, partner.site ] );
} );
function reveal( event ) {
    const section = event.currentTarget;
    if ( section.open ) section.scrollIntoView( { block: 'start' } );
}
</script>

<template>
    <div class="guide-text" tabindex="0">
        <p class="introduction">
            Each star represents a research area. Each planet represents a paper. A building marks
            one result on that planet.
        </p>
        <h3>Open a building</h3>
        <div class="architecture">
            <button
                v-for="{ label, shape, site, planet } in examples.buildings"
                :key="shape"
                type="button"
                :disabled="!site"
                :data-guide-building="shape"
                :style="{ '--signal': site?.signal.color }"
                @click="emit( 'visit', planetPath( planet, site ) )"
            >
                <BuildingIcon
                    :section="shape === 'Dish' ? 'numerical' : 'theory'"
                    :theorem="shape === 'Tower'"
                    :design="site?.building.design"
                />
                <b>{{ label }}</b>
                <span v-if="site" class="code">
                    {{ planet.id }} {{ site.code }}
                    <MapIcon name="next" />
                </span>
                <span v-else>None in this map</span>
            </button>
        </div>
        <h3>Check a result version</h3>
        <div class="guide-checks">
            <button
                v-for="{ key, n, signal, label } in checks.sectors"
                :key="key"
                type="button"
                :data-guide-status="key"
                :style="{ '--signal': signal.color }"
                @click="emit( 'visit', checkPath( 'all', key ) )"
            >
                <b aria-hidden="true">{{ signal.symbol }}</b>
                {{ label }}
                <strong>{{ n }}</strong>
                <MapIcon name="next" />
            </button>
        </div>
        <p class="note">
            AI assessments are provisional. A check applies only to the stated result and its
            assumptions.
        </p>
        <div class="chapters">
            <details @toggle="reveal">
                <summary>
                    <MapIcon name="focus" />
                    Move and search
                    <MapIcon name="collapse" />
                </summary>
                <p>
                    Select a star to see its papers. Earlier papers have smaller orbits. Larger
                    planets have more results. Rings mark core papers. Lines show links. The
                    distance between two stars has no research meaning.
                </p>
                <p>
                    Point to a star, planet or route number for a preview. On a touchscreen, press
                    and hold. Release to close the preview. Select IDs to label the planets.
                </p>
                <p>
                    Preview a planet to see the IDs of linked papers on the overview. Arrows point
                    to the cited paper or the source of a framework. Shared problems and method
                    comparisons have no arrows. One pair can have several links.
                </p>
                <p>
                    The counts follow the active filters. If a line cannot fit, a dashed circle
                    still marks the other planet. Hold Shift and select the planet to see all its
                    links and sources. You can also press Shift + Enter.
                </p>
                <dl class="shortcuts">
                    <dt>Rotate</dt>
                    <dd>Drag, or hold Shift and press an arrow key.</dd>
                    <dt>Pan</dt>
                    <dd>Drag with two fingers, hold Shift and drag, or use the arrow keys.</dd>
                    <dt>Zoom</dt>
                    <dd>Scroll, pinch, or press + or −. Press Home to reset.</dd>
                    <dt>Pin links</dt>
                    <dd>
                        Press P during a planet preview. You can also open Links, select Pick on map
                        and choose a planet. Select a second paper to see each link and its sources.
                        Point to a result or use Tab to highlight the links that name it.
                    </dd>
                    <dt>Fit pair</dt>
                    <dd>
                        Show both planets together. Select Zoom back to restore the previous view.
                        Compare, Find a path, Fly and Maps use the pinned papers. A bookmark keeps
                        the papers and link filters. Press Escape to remove the second paper, then
                        press it again to clear the pin.
                    </dd>
                    <dt>Search</dt>
                    <dd>
                        Press / and enter a paper ID. Add a building code for a specific result, for
                        example N3 T4. Enter #T4 to find T4 on any paper.
                    </dd>
                    <dt>Size</dt>
                    <dd>
                        In Search papers, select Planet sizes. Sort by size, theory results or
                        numerical work. Filters keep each planet at its full size. Use the arrow
                        keys to move between planets.
                    </dd>
                    <dt>Navigate</dt>
                    <dd>
                        Press Tab to see a skip button. Press Enter to skip the map or Tab to
                        explore its items.
                    </dd>
                    <dt>Theorem matrix</dt>
                    <dd>
                        Open the grid in the top bar to see all theory results and their reviews.
                    </dd>
                    <dt>Help</dt>
                    <dd>Press ? for this guide. Press Escape to close a preview or go back.</dd>
                </dl>
                <p>
                    Select Expand map to hide the panel. Select Details or press Escape to restore
                    it.
                </p>
                <template v-if="topics.length">
                    <p>
                        In Search papers, select Explore shared topics. Choose a term to see which
                        records contain those words. The map checks titles, keywords, Atlas
                        summaries and reading questions. A shared term adds no link.
                    </p>
                    <button
                        type="button"
                        class="try"
                        data-guide="topics"
                        @click="emit( 'visit', topicPath() )"
                    >
                        Explore {{ countLabel( topics.length, 'shared topic' ) }}
                        <MapIcon name="next" />
                    </button>
                </template>
            </details>
            <details @toggle="reveal">
                <summary>
                    <MapIcon name="checks" />
                    Buildings and checks
                    <MapIcon name="collapse" />
                </summary>
                <p>
                    T marks theorems and other theoretical results, such as lemmas. N marks
                    numerical results and Atlas examples. The codes match the paper reader.
                </p>
                <p>
                    In Orbit or Land, select a building to focus on it. Select it again or choose
                    Exit focus to return to your previous view. Select another building to focus on
                    it.
                </p>
                <p>
                    Two antennas mark a theorem record with two printed numbers. An octagonal roof
                    marks a proposition. A stepped roof marks a lemma. A hall with two wings marks a
                    corollary.
                </p>
                <p>
                    The result type or number can identify a theorem. For a full text contribution,
                    the map also checks the opening statement and the source location. One record
                    can cover several numbers. Select Indexed theorems in Result checks to see only
                    the records in a paper's theorem index.
                </p>
                <template v-if="examples.center?.sites.length">
                    <p>
                        Drag to turn the planet. Select Far side or press End on the globe to turn
                        it halfway around. A half circle marks buildings on the far side in the
                        list. Select any building in the list to bring it into view.
                    </p>
                    <p>
                        On the globe, a text mention brings two results closer. A common section,
                        source record or phrase also affects their positions. These distances do not
                        measure the strength of the evidence.
                    </p>
                    <p>
                        Point to a building or use Tab to focus it. On a touch screen, touch and
                        hold a building on the globe. The preview gives the distance to the nearest
                        building. After you select a building, the other previews give the distance
                        to your selection. A dashed white line measures the distance. A half circle
                        beside a code indicates the far side. Only gold arrows show text mentions.
                    </p>
                    <p>
                        In a close view, point to a building in the list to check its distance. If
                        you cannot see it on the planet, a small map shows the two hemispheres when
                        space permits. A solid circle marks the building you point to.
                    </p>
                    <p>
                        Select Measure in orbit. Select two buildings on the globe or in the list.
                        You can turn the globe between selections. If you already have a result
                        open, select only the second building. To cancel the measurement, select the
                        first building again or press Escape.
                    </p>
                    <p>
                        To open the pair in a preview, hold Shift and click the building or press
                        Shift + Enter. Select Land to see the same pair in the two districts.
                    </p>
                    <p>
                        Select Building locations on a planet with two or more results. Each ring
                        adds 45° from the center. Select a building to read the sources for that
                        pair. Select Both sides to see each building on one of two maps. The maps
                        show the same route and the coordinates of both buildings. Select Center on
                        to measure from the second building.
                    </p>
                    <p>
                        Select T × N to compare theory results with experiments and methods on one
                        planet. Each cell shows the angle between two buildings. Shorter bars
                        indicate smaller angles. Select a cell to read the records. Switch to Both
                        sides to see the pair on the globe.
                    </p>
                    <p>
                        In Both sides, select Save this pair to download an SVG map with the
                        distance and both results. For a map of all buildings without a route,
                        select Checks on the planet. Then select Save planet map.
                    </p>
                    <p>
                        Select Show both on the globe to measure the angle between the two
                        buildings. Select the angle to open the chart again. Land highlights the
                        same pair in the grid. The angle always applies to the globe. Select Compare
                        results to read the statements, assumptions and checks side by side.
                    </p>
                    <p>
                        A gold arrow shows a text mention. Point to it to see which result mentions
                        the other one. Select it to read the passage. Use Arrows to hide or show the
                        arrows. Select Text mentions for the full list.
                    </p>
                    <p>
                        Select Land to group the buildings by type. Rectangular platforms hold
                        theory results (T). Round platforms hold numerical experiments and methods
                        (N). Steel walkways join adjacent platforms in each section. The walkways
                        have no mathematical meaning.
                    </p>
                    <p>
                        Select Globe positions to see where the buildings were in orbit. Choose two
                        buildings and select Show in grid to find them on the ground. Select Orbit
                        to return to the globe.
                    </p>
                    <button
                        type="button"
                        class="try"
                        data-guide="land"
                        @click="emit( 'visit', planetPath( examples.center, null, true ) )"
                    >
                        Land on {{ examples.center.id }}
                        <MapIcon name="land" />
                    </button>
                </template>
                <p>
                    On a planet, select a result type or a check status to highlight its buildings.
                    Select Inspect to open the first match. Use the arrows to visit other matches.
                    Select Clear to restore all buildings.
                </p>
                <p>
                    For example, in orbit, select Numerical. Point to a theory building to find the
                    nearest highlighted experiment or method. You can also select Theory and start
                    at a dish. The buildings stay in place.
                </p>
                <p>
                    Open Statement and scope to check the assumptions. Read the review notes. For a
                    proposed correction, compare the revised assumptions with the original ones. The
                    original result keeps its own assessment.
                </p>
                <p>
                    Select Checks on a planet to see its results. In the overview, select the result
                    count. Each ring shows the share of results with each status. Use Source to
                    limit the counts to full text, abstracts, publisher excerpts or Atlas examples.
                    External paper checks do not change the building colors.
                </p>
                <dl>
                    <template v-for="{ key, signal, label } in checks.sectors" :key="key">
                        <dt :style="{ color: signal.color }">{{ signal.symbol }} {{ label }}</dt>
                        <dd>{{ confidenceExplanations[ key ] }}</dd>
                    </template>
                </dl>
                <button
                    type="button"
                    class="try"
                    data-guide="checks"
                    @click="emit( 'visit', checkPath() )"
                >
                    Open result checks
                    <MapIcon name="next" />
                </button>
            </details>
            <details v-if="atlas.sites.length" data-types @toggle="reveal">
                <summary>
                    <MapIcon name="land" />
                    Building designs
                    <MapIcon name="collapse" />
                </summary>
                <p>
                    Select a type to see all results of that type on the map. Select a code to land
                    at one example. The color and symbol show the check for that result.
                </p>
                <BuildingTypes
                    :sites="atlas.sites"
                    examples
                    paper-ids
                    @show="emit( 'visit', checkPath( $event ) )"
                    @choose="
                        emit(
                            'visit',
                            planetPath( atlas.planets.get( $event.claim.paperId ), $event, true ),
                        )
                    "
                />
                <p>
                    The equipment beside a dish follows the number on the result. A figure and a
                    table in the same record share one dish.
                </p>
                <p>
                    You can also select a type in Search papers. The planet keeps your type and
                    check filters when you open it. Select Clear to see all results again.
                </p>
            </details>
            <details v-if="examples.experiment" @toggle="reveal">
                <summary>
                    <MapIcon name="experiment" />
                    Repeat the interior experiment
                    <MapIcon name="collapse" />
                </summary>
                <p>
                    Open the dish below and select Run interior experiment. Change the number of
                    points or the radius to compare two midpoint rules. You can download both series
                    as JSON.
                </p>
                <p>
                    This Atlas example tests the operator at one interior point. The boundary
                    theorems need separate checks.
                </p>
                <button
                    type="button"
                    class="try"
                    data-guide="example"
                    @click="
                        emit(
                            'visit',
                            planetPath(
                                atlas.planets.get( examples.experiment.claim.paperId ),
                                examples.experiment,
                            ),
                        )
                    "
                >
                    Open {{ examples.experiment.claim.paperId }} {{ examples.experiment.code }}
                    <MapIcon name="next" />
                </button>
            </details>
            <details @toggle="reveal">
                <summary>
                    <MapIcon name="routes" />
                    Read the links
                    <MapIcon name="collapse" />
                </summary>
                <p>
                    A line between stars combines links between two areas. Wider lines carry more
                    links. An arrow appears only when all links point the same way. Select a number
                    on the overview to see the two systems together.
                </p>
                <p>
                    On this map, each planet has a link to the other system. A and B identify the
                    two stars. Select a count to filter by direction. Select that count again to
                    show all directions. The planets keep their positions. Point to a line to see
                    the two paper IDs. On a touchscreen, press and hold.
                </p>
                <dl>
                    <template v-for="( type, key ) in relationTypes" :key="key">
                        <dt :style="{ color: lanes[ key ].color }">
                            <svg
                                width="52"
                                height="16"
                                viewBox="0 0 52 16"
                                fill="none"
                                stroke="currentColor"
                                stroke-width="2"
                                aria-hidden="true"
                            >
                                <path d="M1 8h48" :stroke-dasharray="lanes[ key ].dash || null" />
                                <path v-if="type.directed" d="m42 2 7 6-7 6" />
                            </svg>
                            {{ type.label }}
                        </dt>
                        <dd>{{ type.description }}</dd>
                    </template>
                </dl>
                <p>
                    Select Links on a planet. You can also select a planet with Shift held down.
                    Each outer arc marks a research area. From and To count outgoing and incoming
                    arrows. Undirected counts links without arrows.
                </p>
                <p>
                    The Links view and the saved map enlarge the planet at the center. Compare the
                    sizes of the outer planets. Each size includes all results on that paper, even
                    when you see only one of its buildings.
                </p>
                <p>
                    Select a line for its source. For a citation, select Reference checks. A primary
                    reference can confirm a citation even when the metadata has no matching DOI. A
                    citation alone cannot establish a proof dependency.
                </p>
                <button
                    v-if="examples.path"
                    type="button"
                    class="try"
                    data-guide="links"
                    @click="emit( 'visit', neighborPath( atlas.planets.get( examples.path.from ) ) )"
                >
                    Show links for {{ examples.path.from }}
                    <MapIcon name="next" />
                </button>
                <template v-if="atlas.mentionPlanets.length">
                    <p>
                        On a single planet, a gold arrow points from a passage in one result to the
                        result it names. Select the arrow to read that passage. It can explain why a
                        theorem does not apply. Each building keeps its own check status. Select
                        Land to see both buildings among all the results. Use Reset view to find the
                        arrow again.
                    </p>
                    <button
                        type="button"
                        class="try"
                        data-guide="mentions"
                        @click="emit( 'visit', mentionPath() )"
                    >
                        Show text mentions within papers
                        <MapIcon name="next" />
                    </button>
                </template>
                <p>
                    The file covers {{ countLabel( atlas.planets.size, 'paper' ) }} and
                    {{ countLabel( atlas.sites.length, 'result' ) }} in this selection. It lists paper
                    links, result pairs, text mentions and shared topics separately. It includes
                    each building's coordinates and the distances on each globe. Line filters do not
                    change the file.
                </p>
                <button
                    type="button"
                    class="try"
                    data-map-records
                    @click="downloadJson( 'galaxy-relations.json', mapRecords( atlas ) )"
                >
                    Download map data (JSON)
                    <MapIcon name="download" />
                </button>
            </details>
            <details @toggle="reveal">
                <summary>
                    <MapIcon name="path" />
                    Find a reading path
                    <MapIcon name="collapse" />
                </summary>
                <p>
                    Select Find a path to connect two papers in the fewest steps. This search
                    follows the arrows. Parallel links count as one step. Use the arrows beside the
                    path number to see other paths of the same length.
                </p>
                <p>
                    If the search finds no path, look for Fewest filter changes. Select an option to
                    add the link types it names. Some paths exist only in reverse. The counts for
                    common references use all citations in this map.
                </p>
                <p>
                    Select Read along this path. Select a paper ID below the map to change stops.
                    Select a line between two IDs to inspect a link. The path name above the map
                    returns to the complete route.
                </p>
                <button
                    v-if="examples.path"
                    type="button"
                    class="try"
                    data-guide="path"
                    @click="emit( 'visit', tracePath( examples.path.from, examples.path.to ) )"
                >
                    {{ examples.path.from }} to {{ examples.path.to }} ·
                    {{ countLabel( examples.path.distance, 'step' ) }}
                    <MapIcon name="next" />
                </button>
                <template v-if="examples.path">
                    <p>
                        Select Fly path to visit the planets in order. Select Play or move the
                        slider to the right. Each colored marker opens the source for one link.
                        Pause at a planet to see its results. Select Land to inspect the buildings.
                    </p>
                    <p>
                        Select Flight above the map to return to the same position. With reduced
                        motion, Play moves directly from one stop to the next.
                    </p>
                    <button
                        type="button"
                        class="try"
                        data-guide="fly"
                        @click="emit( 'visit', flyPath() )"
                    >
                        <MapIcon name="flight" />
                        Try a flight
                        <MapIcon name="next" />
                    </button>
                    <p>
                        To choose your own route, select Edit stops on the map. Each outer planet is
                        one step from the center. Select Before or After to add stops at either end
                        of the plan. The flight follows the arrows. You can visit each paper once.
                        Select Remove to drop the stop at the center.
                    </p>
                    <button
                        type="button"
                        class="try"
                        data-guide="plan"
                        @click="emit( 'visit', planPath() )"
                    >
                        <MapIcon name="flight" />
                        Plan a flight
                        <MapIcon name="next" />
                    </button>
                </template>
                <template v-if="hasPath">
                    <p>
                        To connect buildings, select Find a path between results. Follow the gold
                        arrows to read the original mentions. The other lines connect two results
                        that a link names. Select any line to check its source.
                    </p>
                    <p>
                        You can read these paths in either direction. The arrows keep their original
                        direction. A mention can describe a limitation. Check each result
                        separately.
                    </p>
                    <p>
                        Select Orbit to visit each stop on its globe. The white corners mark the
                        current stop. Use the arrows beside the stop number or select a numbered
                        button. Select Diagram to see the whole path.
                    </p>
                    <button
                        type="button"
                        class="try"
                        data-guide="result-path"
                        @click="emit( 'visit', resultPathHref() )"
                    >
                        Find a path between results
                        <MapIcon name="next" />
                    </button>
                </template>
            </details>
            <details @toggle="reveal">
                <summary>
                    <MapIcon name="compare" />
                    Compare two papers
                    <MapIcon name="collapse" />
                </summary>
                <p>
                    Select Compare. Choose two papers, then select a building on each. You can
                    rotate the planets separately. Select Compare results to read both versions and
                    their evidence. Select Galaxy in the reader to return.
                </p>
                <p>
                    Select Links to see the records that connect the papers. A record lists both
                    results only if its sources name both result IDs. Comparing independent results
                    adds no link to the Atlas.
                </p>
                <p>
                    Select In common to compare author names and highlighted passages from both
                    papers. Select a matching name for its timeline. Expand a topic to check the
                    words in each record. Matching words or names do not create a link.
                </p>
                <p>
                    Select Shared citations. Both cite shows common references. Cite both shows
                    papers that cite the two papers together. Select an arrow to inspect its source.
                </p>
                <button
                    v-if="comparison"
                    type="button"
                    class="try"
                    data-guide="compare"
                    @click="emit( 'visit', comparison )"
                >
                    Compare {{ examples.origin.key }} and {{ examples.partner.key }}
                    <MapIcon name="next" />
                </button>
                <template v-if="examples.origin">
                    <p>
                        In Result checks, select Results in links. Select a building to see other
                        results that the same link records name. A record can name several results.
                        Select a line for its source.
                    </p>
                    <button
                        type="button"
                        class="try"
                        data-guide="linked"
                        @click="emit( 'visit', linkedPath( examples.origin, examples.partner ) )"
                    >
                        Follow {{ examples.origin.key }} across papers
                        <MapIcon name="next" />
                    </button>
                </template>
            </details>
            <details @toggle="reveal">
                <summary>
                    <MapIcon name="saved" />
                    Save results and import a packet
                    <MapIcon name="collapse" />
                </summary>
                <p>
                    Select a building. Select Save to packet, then Saved map. Rings count only saved
                    results. Select Checks for the totals. Lines connect papers. Some papers have no
                    direct link.
                </p>
                <p>
                    Select the center planet to open its result. To compare results, select an outer
                    planet. Check the two numbers. Select Compare results.
                </p>
                <p>
                    Select Research packet to export a file or add results from a file. Your
                    selection stays in this tab. The address alone cannot transfer a packet.
                </p>
                <button
                    type="button"
                    class="try"
                    data-guide="saved"
                    @click="emit( 'visit', savedPath() )"
                >
                    Open saved map
                    <MapIcon name="next" />
                </button>
            </details>
            <details v-if="atlas.years.length" @toggle="reveal">
                <summary>
                    <MapIcon name="timeline" />
                    Explore by publication year
                    <MapIcon name="collapse" />
                </summary>
                <p>
                    Select Timeline. Each bar counts papers in one year. The colors identify the
                    systems. Drag the slider to any year. The arrows and Play skip years with no
                    papers.
                </p>
                <p>
                    Select an author name or a shared topic to follow those papers over time. The
                    list highlights the matching text. The author filter uses the exact name in each
                    Atlas record. Different people can have the same name.
                </p>
                <p>
                    White arcs mark papers from the selected year. A dotted circle marks a system
                    with no papers yet. Select the circle to see its first publication.
                </p>
                <p>
                    A link appears when both papers enter the map. A reference can identify an
                    earlier manuscript. Checks always show the current record for each result
                    version.
                </p>
                <button
                    type="button"
                    class="try"
                    data-guide="year"
                    @click="emit( 'visit', yearPath( atlas.years[ 0 ] ) )"
                >
                    Start in {{ atlas.years[ 0 ] }}
                    <MapIcon name="next" />
                </button>
            </details>
            <details @toggle="reveal">
                <summary>
                    <MapIcon name="star" />
                    Locate a paper in 2D or 3D
                    <MapIcon name="collapse" />
                </summary>
                <p>
                    Track the same papers on three maps. Select Play or move the slider. In 2D, each
                    group shows a research area. In 3D, height shows the publication year. In
                    Galaxy, earlier papers have inner orbits in each system. Select a planet to
                    change the focus paper. Select its label to open the surface.
                </p>
                <p>
                    Press Tab to reach the focus planet. Use Left and Right to move between orbits.
                    Use Up and Down to change the research area. Press Enter to select the focus
                    paper. To add or remove the second paper, use Shift + Enter or hold Shift and
                    select a planet.
                </p>
                <button
                    v-if="examples.center"
                    type="button"
                    class="try"
                    data-guide="maps"
                    @click="emit( 'visit', mapPath() )"
                >
                    Compare maps
                    <MapIcon name="next" />
                </button>
                <p>
                    At the bottom of a planet's surface panel, select 2D to center the paper on the
                    map. Select 3D to inspect the paper by year. Select Galaxy to return to the same
                    result. These buttons appear for papers in your map selection.
                </p>
                <button
                    v-if="examples.center"
                    type="button"
                    class="try"
                    data-guide="paper"
                    @click="emit( 'visit', planetPath( examples.center ) )"
                >
                    Open planet {{ examples.center.id }}
                    <MapIcon name="next" />
                </button>
            </details>
        </div>
    </div>
</template>
<style scoped>
.guide-text {
    padding: 0 21px 18px;
    overflow-y: auto;
    overscroll-behavior: contain;
    scroll-padding: 6px;
    font-size: 14px;
    line-height: 1.5;
    color: #cadae6;
}
.guide-text:focus-visible {
    outline-offset: -3px;
}
.guide-text h3 {
    margin: 15px 0 8px;
    font-size: 15px;
    font-weight: 660;
    color: var(--star-ink);
}
.guide-text p {
    margin: 8px 0;
}
p.introduction {
    margin-top: 0;
}
.guide-text .note {
    font-size: 13px;
    color: #b3c8d9;
}
.guide-text button,
.guide-text summary {
    display: flex;
    align-items: center;
    gap: 9px;
    min-height: 40px;
    text-align: left;
    line-height: 1.35;
}
.architecture {
    display: grid;
    grid-template-columns: repeat(3, minmax(0, 1fr));
    gap: 7px;
}
.architecture button {
    flex-direction: column;
    gap: 4px;
    padding: 9px 3px 8px;
    text-align: center;
    color: var(--signal, var(--star-muted));
    border: 1px solid var(--star-edge);
    background: linear-gradient(155deg, #183349 0, #0e2235 68%);
    font-size: 13px;
}
.architecture b {
    color: var(--star-ink);
    font-weight: 600;
    margin-bottom: auto;
}
.architecture button:disabled {
    opacity: 0.67;
}
.code {
    display: flex;
    align-items: center;
    margin-left: 8px;
    font: 650 13px/1.3 var(--star-mono);
}
.code .map-icon {
    width: 14px;
    height: 14px;
}
.guide-checks {
    border: 1px solid var(--star-edge);
    border-radius: 8px;
    background: #0c1d2f;
}
.guide-checks button {
    background: transparent;
    border: 0;
    padding: 5px 11px;
    width: 100%;
    color: var(--signal);
    font-weight: 540;
}
.guide-checks button + button {
    border-top: 1px solid var(--star-edge);
    border-radius: 0;
}
.guide-checks button:hover,
.architecture button:enabled:hover,
.guide-text .try:hover {
    background: #19354d;
}
.guide-checks b {
    width: 18px;
    text-align: center;
    font-size: 17px;
}
.guide-checks strong {
    margin-left: auto;
    font: 650 14px/1.3 var(--star-mono);
}
.chapters {
    margin-top: 15px;
}
details {
    border-top: 1px solid var(--star-edge);
}
summary {
    list-style: none;
    padding: 7px 2px;
    cursor: pointer;
    color: var(--star-ink);
    font-weight: 600;
}
summary::-webkit-details-marker {
    display: none;
}
.map-icon {
    width: 17px;
    color: var(--star-accent);
}
summary .map-icon:last-child {
    margin-left: auto;
}
details[open] {
    padding-bottom: 12px;
}
details[open] summary,
summary:hover {
    color: var(--star-accent);
}
details[open] summary .map-icon:last-child {
    transform: rotate(180deg);
}
dl {
    margin: 12px 0 4px;
}
dt {
    display: flex;
    align-items: center;
    gap: 8px;
    font-weight: 600;
}
dd {
    margin: 4px 0 12px;
}
.shortcuts {
    display: grid;
    grid-template-columns: auto 1fr;
    align-items: baseline;
    gap: 8px 13px;
}
.shortcuts dd {
    margin: 0;
}
.shortcuts dt {
    color: var(--star-accent);
}
.guide-text .try {
    margin: 10px 0 4px;
    padding: 7px 11px;
    color: var(--star-accent);
    border: 1px solid var(--star-edge);
    background: #10273b;
    font-weight: 600;
}
@media (max-width: 400px) {
    .guide-text {
        padding-inline: 13px;
    }
    .architecture {
        gap: 4px;
    }
    .architecture button {
        font-size: 12px;
        padding-inline: 2px;
    }
    .guide-checks button {
        padding-inline: 7px;
        gap: 6px;
        font-size: 13px;
    }
}
</style>
