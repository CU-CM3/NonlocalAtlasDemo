> Nonlocal Atlas is an earlier version of Nonlocal Nexus. See the [Nonlocal Nexus repository](https://github.com/CU-CM3/NonlocalNexus) for the current version.

# Nonlocal Atlas

Nonlocal Atlas is a Vue 3 literature map for exploring papers, citations, and research evidence.

## Reading Lean and numerical evidence

- Open `#paper/S12/S12-T4.10%402?section=theory` for a revised result with an explicit exterior-data convention. Compare it with `#paper/S12/S12-T5.6%402?section=theory` to see where finite quadrature changes the refinement path.
- The original review colors remain on the result tiles. Blue Lean and numerical marks record separate checks. Light blue means partial coverage in the indicated category. Dark blue covers one exact mathematical statement or one complete recorded experiment. A green review or a blue numerical mark cannot supply a Lean proof.
- **Fully verified** names one primary Lean theorem with a statement comparison, a pinned paper edition, and matching proof and target fingerprints. The supporting lemmas keep their own labels. A revised result covers only its displayed version. Models and worked examples have dedicated labels and never count as partial proofs.

The [imported proof set](https://github.com/CU-CM3/NonlocalNexus/tree/c0f4c7ebbc8a05c1297ddd59969efd06ca4b98e9/lean) adds 26 explicit revisions alongside their original entries. The library lists 605 versions of 579 theoretical results. Of these results, 499 have a full proof for one version. They cover 295 paper statements and 204 revised statements.

For example, compare the [original P4 entry](https://cu-cm3.github.io/NonlocalAtlasDemo/#paper/P4/P4-result-2%401?section=theory) with its [revised operator limit](https://cu-cm3.github.io/NonlocalAtlasDemo/#paper/P4/P4-result-2%402?section=theory). The original keeps its model label. The new proof establishes whole-space operator convergence on H¹ data. Convergence of solutions remains outside its scope.

For nine results in E5 and E6, the paper statement and the earlier Atlas revision have separate proofs. The [earlier proof index](EARLIER_PROOFS.md) pairs each current result with the original record of its revised statement, including the review and exact Lean lines. Only the current statement contributes to the totals.

The [NonLocalLib snapshot](kernel/README.md) contains a reusable Lean library and separate paper applications. Build or start the site as described below. Choose **Lean library**, or append `?lean=` to the local site address. Use **With Lean evidence** in [the results view](#browse-and-search) to select theoretical results with linked declarations. Numerical results display only their reproduction status. Models related to an experiment remain available in the separate Lean library. The searchable library also lists unverified versions.

- Open `?lean=S02-lemma-1%401&declaration=NonLocalLib.Application.S02.uniformSpectralError` to compare the Lean type with the paper statement and hypotheses. The paper link preserves the selected declaration. Use **Open cited edition** for the source of this result. The publication record can refer to another edition.
- The public whitelist omits withdrawn papers, refuted versions and results linked through documented issue propagation. Citation alone has no effect on a result's status. Historical reviews remain available for regression checks outside the website.
- Select a numbered square on a paper or in the results matrix. Linked code opens directly in the existing detail panel. Switch between declarations to inspect separate steps, or open the whole file for context. A proof step, related model and worked example have different meanings. The scope note explains what the displayed Lean type covers. A result without a link has no kernel verification here.
- A numerical entry provides its run conditions, measured values, limitations, and data where available. A damaged or missing run record suppresses that numerical mark. The Lean evidence is independent.
- Compare [N3 Figure 1](https://cu-cm3.github.io/NonlocalAtlasDemo/#paper/N3/N3-figure-1%401?section=numerical) with [M1 Figure 5.1](https://cu-cm3.github.io/NonlocalAtlasDemo/#paper/M1/M1-result-7%401?section=numerical). The first reproduces the recorded figure. The second repeats six time refinement tests on a smaller grid. Use **Run again** to recompute a table and its curves. Changing the grid for exploration leaves the recorded evidence and its mark intact.
- Select **Kernel** to browse reusable theorems, their dependencies and the results that use them. Download the source archive for a standalone Lake project.

The site build checks the pinned [receipt](kernel/audit.json), [version bindings](kernel/targets.json), source hashes and archive without invoking Lean. The browser checks the public data against the digest in this build's HTML before showing Lean links. Use localhost or HTTPS for Web Crypto. After the site build, run the checks below from the repository root. The final command requires Lean and rebuilds the proofs.

```sh
node --test "tests/*.test.mjs" kernel/tests/audit.test.mjs lean/test.mjs lean/confidence.test.mjs
node kernel/scripts/audit.mjs --atlas dist/data/public.json
```

The [older five-paper snapshot](lean/README.md) contains 23 theorem records and has its own [audit](lean/audit.json). Its [external library examples](lean/extended/README.md) are uncompiled drafts. Keep those files for comparison. Follow the [current build instructions](kernel/README.md) for new work. See the [acknowledgements](kernel/README.md#acknowledgements-and-provenance) for references to Mathlib, Tau Ceti and PDEAtlas and the distinction between dependencies and design references.

## Development Tracker

[View the timeline in Jot](https://yee172.com/Jot/#/?file=https%3A%2F%2Fraw.githubusercontent.com%2FCU-CM3%2FNonlocalAtlasDemo%2Fmain%2Fdevelopment-tracker.json). The static page shows the version on `main`.

**Edit from the static page.** Open Settings in the upper-right corner. Under **Workspace**, select **Start new workspace**. Confirm the workspace name. Select **Create and open**. Jot opens an editable copy in your browser.

**Import a JSON backup instead**

1. Open the [Jot workspace backup (JSON)](development-tracker.json) on GitHub. Select **Download raw file** to save `development-tracker.json`.
2. Create a blank workspace in [Jot](https://yee172.com/Jot/). The import replaces the contents of the selected workspace.
3. Select **Settings and backup → Current workspace → Import backup**. Choose `development-tracker.json`.

**Save your changes.** In either workspace, select **Settings and backup → Current workspace → Export backup**. Save the downloaded file as `development-tracker.json` in the repository root.

Dates include work on the [original prototype][atlas-import]. When the proposal date is missing, both lines show the completion date.

<details>
<summary>Completed features</summary>

| Feature | Status | Proposed<br>Completed | Notes | Contributors |
| --- | --- | --- | --- | --- |
| 3D paper map | Completed | 2026-12-13<br>[2026-12-13][map-tools] | Explore papers by publication year. | |
| Bundled connections | Completed | 2026-12-13<br>[2026-12-13][map-tools] | Select a bundle to inspect its individual links. | |
| Subgraphs | Completed | 2026-12-13<br>[2026-12-13][map-tools] | Select papers to isolate their connections. | |
| Continuous reading | Completed | 2026-12-13<br>[2026-12-13][map-tools] | Scroll through papers with the contents and checks in sync. | |
| Result comparison | Completed | 2026-12-11<br>[2026-12-11][research-tools] | Compare statements, assumptions, evidence and sources side by side. | |
| Research packets | Completed | 2026-12-11<br>[2026-12-11][research-tools] | Collect results from several papers and export a prompt, JSON evidence or BibTeX references. | |
| External checks | Completed | 2026-12-11<br>[2026-12-11][research-tools] | See what Formal Papers or Pith checked, when and on which edition if known. Download a JSON evidence brief. | |
| AI-reviewed corrections | Completed | 2026-12-09<br>[2026-12-09][corrections] | Compare the original assumptions with the revision and read the separate AI check. | |
| Paper and connection pages | Completed | 2026-12-09<br>[2026-12-09][pages] | Share a direct link to a paper or a connection. | |
| Local catalog search | Completed | 2026-12-09<br>[2026-12-09][catalog] | Search by title, author or DOI for papers outside the current map. | |
| Vue 3 and Vite migration | Completed | 2026-12-08<br>[2026-12-08][vue] | Build the atlas from Vue components with Vite. | |
| Connection importance scores | Completed | 2026-12-08<br>[2026-12-08][importance] | Line width reflects the score, from 1 (background) to 3 (central). | |
| Paper groups | Completed | 2026-12-08<br>[2026-12-08][groups] | Expand or collapse papers by research area. | |
| Relationship types | Completed | 2026-12-05<br>2026-12-05 | Colors distinguish citations, frameworks, shared problems and method comparisons. | |
| Interactive paper map | Completed | 2026-12-04<br>2026-12-04 | Inspect the strength and source of each link. | |
| Layered paper reader | Completed | 2026-12-01<br>2026-12-04 | Read the overview, original statements and evidence together. | |
| Crossref citation checks | Completed | 2026-12-04<br>2026-12-04 | Check citation DOIs against Crossref reference lists and inspect unmatched citations. | |
| N3 quadrature experiment | Completed | 2026-12-04<br>2026-12-04 | Compare midpoint errors at one interior point with and without second-moment correction. | |

</details>

<details>
<summary>Deferred and archived features</summary>

| Feature | Status | Proposed<br>Completed | Notes | Contributors |
| --- | --- | --- | --- | --- |
| Live Crossref keyword search | Archived | 2026-12-04<br>2026-12-04 | [Local catalog search][catalog] replaced live queries on 2026-12-09. | |

</details>

[map-tools]: https://github.com/CU-CM3/NonlocalAtlasDemo/commit/d8bd943c895766acabf40cbfbb40c2428313dfc0
[research-tools]: https://github.com/CU-CM3/NonlocalAtlasDemo/commit/4d6edd3ffd7dce695df43ff121b0e3bbcc2e6701
[corrections]: https://github.com/CU-CM3/NonlocalAtlasDemo/commit/c668ff6726c8729da6998e3663d66d0f48cb92f9
[pages]: https://github.com/CU-CM3/NonlocalAtlasDemo/commit/a93338a88ed4144ae1c74c3064c426120b03a6c3
[catalog]: https://github.com/CU-CM3/NonlocalAtlasDemo/commit/5e70afe929d096f09bd23647d7beda1f92b9ec4c
[vue]: https://github.com/CU-CM3/NonlocalAtlasDemo/commit/d7d9637e2b64357758640c0510248b2df8b315bc
[importance]: https://github.com/CU-CM3/NonlocalAtlasDemo/commit/2e1155f5369c66724245d0864dc0baa98102b8af
[groups]: https://github.com/CU-CM3/NonlocalAtlasDemo/commit/3a25a77bd79c5c70a1f07462addb2aaa0656d85a
[atlas-import]: https://github.com/CU-CM3/NonlocalAtlasDemo/commit/4bb8c1cfafadbf1ca5d0ecaa2634a259283bec38

## Update the atlas

Edit [src/data/atlas.json](src/data/atlas.json). Use the existing records as examples.

- A new atlas needs `schemaVersion: "0.2"`, `title`, `scope`, and `papers`. You can omit unused collections. The reader still accepts version 0.1.
- Give each paper a unique `id`. Set `cluster` to group papers and `tier` to `core` or `secondary`.
- Use `mapLabel` for a short topic name in the overview. The map uses `shortTitle` if you omit it.
- Use `conclusion` for the paper's main finding. The page uses `summary` if you omit it.
- Set `referenceCount` to the bibliography total. Add its URL in `referenceSource`. For a Crossref count, use the record in `citationSource`. Omit the total if it is unknown.
- Set `visibility` to `"public"` for each published record and every record it references.

### Paper contributions

Each row in `claims` represents one square on one paper page. Set `paperId` and choose `section: "theory"` or `section: "numerical"`. Use `claimKind` for a more specific description, such as `theorem`, `lemma`, or `demo`. A convergence theorem can belong to theory even when it describes a numerical method.

Give a theorem and its experiment separate IDs, statements, assumptions, and scopes. For example, [the coupling paper](src/data/atlas.json) uses `S05-result-2@1` for stability and `S05-result-3@1` for the numerical approximation. Keep the exact source edition in `sourceVersion`, the link in `sourceUrl`, and the theorem, page, or table in `locator`. Set `extractionStatus` to `full_text_statement`, `source_excerpt`, `abstract_contribution`, `derived_example`, or `repaired_statement`. When a condition or conclusion changes, preserve the earlier record and link the new version to it with a `repairs` edge. Check the new version separately.

Use the versioned result ID in `reviews[].claimId`, `evidence[].claimId`, and link sources. When a statement changes materially, give the revision a new ID and version. Keep earlier reviews with the version they checked. The page derives confidence from these records.

Keep proposed atlas corrections in `corrections`. Give each proposal a unique versioned `id` and link `reviewId` to the original concern or inconclusive AI assessment. Include the revised `statement`, changed `assumptions`, `reasoning`, source `locator`, and a separate AI `check` with its `result`. Only one public correction per review is allowed. Only a passing check can change the square to light green. The original claim, review, and verdict stay intact.

### Paper and group links

- Record a citation once in `edges` with `kind: "cites"`. Set `from` to the citing paper and `to` to the cited paper. The page derives incoming and outgoing counts from the published graph. It reads each endpoint's description from its paper record.
- Use `relations` for a framework, shared problem, or comparison. List the supporting citations in `edgeIds`. A framework citation must point in the same direction as the framework link. Use `sources[].claimIds` to link to individual results.
- Use one public `groupNotes` entry per pair with an `id`, `visibility`, `title`, `summary`, and `edgeIds`. Each cited edge must connect the same two groups. When a filter hides a supporting citation, the page describes a visible link instead.

A citation in either direction counts once per neighbor when a primary bibliography audit confirms it. The build repeats the check after each removal. All candidate records and IDs stay in the source file.

The reading edition omits withdrawn papers, results on hold, refuted versions and results connected to those versions by a documented chain of issue propagation. Citations, ordinary mathematical dependencies and independent repairs are evaluated separately. Archive tests run against the retained editorial records. The site, search index and downloadable kernel use the reading edition.

## Browse and search

The map opens in **2D** with **Bundled** lines. Select a thick line to see its links. Choose **Original** for separate lines, **3D** to explore papers by year, or **Galaxy** to explore research areas.

Select a paper, a connection, or a group count on a line to open its page. **Paper map** restores the diagram. Browser Back returns to the previous page. Each page has a shareable address, such as `#paper/N3` or `#link/N3-cites-N2`.

Select a numbered square to read the result, assumptions, and evidence. White means there is no qualifying check. Gray means a correctness review left a question open. Pale red marks a concern. Red marks a refuted statement with a negative review citing a verified counterexample for that version.

| Shade | Label | What the record supports |
| --- | --- | --- |
| Pale green | Possibly correct after fix | A separate check favors the proposed correction. The original assessment stays on record. |
| Medium green | Possibly correct | A favorable AI assessment can suffice. A passing analytical review alone also falls here. |
| Dark green | Supported | The record has an explicit supported verdict with supporting checks or a passed analytical evidence record. Look at the argument and its assumptions. |

The square keeps the original assessment. Purple requires a passing analytical review with `expert: true`. A separate light blue mark shows a checked proof step or a partial numerical reproduction. Dark blue is reserved for a faithful full proof or a reproducible instance of the stated numerical task. Read the label for the type of check. An outlined model or worked example has checked code, without a theorem-level guarantee.

Provisional AI assessments use `method: "ai_review"` and `purpose: "correctness"`. A pass means the argument appears sound under the listed assumptions. A concern can identify a missing assumption, a proof gap, or a possible counterexample. Open the square to see which issue applies. These checks leave the atlas verdict unchanged. The interior experiment on the Neumann paper has its own assessment and reproducibility record.

Paper pages count citations across the published map. The outgoing fraction compares mapped citations with the paper's recorded reference total. A preprint can differ from the published edition. Crossref can omit references. Other connections appear separately. Group pages retain the map filters that determined the count.

Select the paper count to browse mapped papers by group. **Find papers** searches the NonlocalAtlas catalog and excludes the entire published map, even when a filter hides some papers. The build compares normalized DOIs because the two projects can assign the same ID to different papers.

Search and export run in the browser. Only **Check citations** sends map DOIs to Crossref.

- At 18% zoom or less, each dot represents one paper.
- Use **Find results** to compare results or collect them in a research packet. Export a prompt, JSON evidence, or BibTeX references.
- Open **External checks** to see which projects reviewed a paper. Atlas evidence determines result confidence. Preview updates with `npm run update:checks -- --dry-run`, then save them with `npm run update:checks`.

## Preview and build

Use Node.js 22.12 or newer.

```sh
npm ci
npm run dev
```

Open the local URL. The page reloads when you save your data.

Run `npm run build` to validate the data and build `dist/`. Use `npm run preview` to check the build.
