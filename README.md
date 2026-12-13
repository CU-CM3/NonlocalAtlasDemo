# Nonlocal Atlas

Nonlocal Atlas is a Vue 3 literature map for exploring papers, citations, and research evidence.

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

Give a theorem and its experiment separate IDs, statements, assumptions, and scopes. For example, [the coupling paper](src/data/atlas.json) uses `S05-result-2@1` for stability and `S05-result-3@1` for the numerical approximation. Keep the exact source edition in `sourceVersion`, the link in `sourceUrl`, and the theorem, page, or table in `locator`. Set `extractionStatus` to `full_text_statement`, `source_excerpt`, `abstract_contribution`, or `derived_example`.

Use the versioned result ID in `reviews[].claimId`, `evidence[].claimId`, and link sources. When a statement changes materially, give the revision a new ID and version. Keep earlier reviews with the version they checked. The page derives confidence from these records.

Keep proposed atlas corrections in `corrections`. Give each proposal a unique versioned `id` and link `reviewId` to the original concern or inconclusive AI assessment. Include the revised `statement`, changed `assumptions`, `reasoning`, source `locator`, and a separate AI `check` with its `result`. Only one public correction per review is allowed. Only a passing check can change the square to light green. The original claim, review, and verdict stay intact.

### Paper and group links

- Record a citation once in `edges` with `kind: "cites"`. Set `from` to the citing paper and `to` to the cited paper. The page derives incoming and outgoing counts from the published graph. It reads each endpoint's description from its paper record.
- Use `relations` for a framework, shared problem, or comparison. List the supporting citations in `edgeIds`. A framework citation must point in the same direction as the framework link. Use `sources[].claimIds` to link to individual results.
- Use one public `groupNotes` entry per pair with an `id`, `visibility`, `title`, `summary`, and `edgeIds`. Each cited edge must connect the same two groups. When a filter hides a supporting citation, the page describes a visible link instead.

A citation in either direction counts once per neighbor when a primary bibliography audit confirms it. The build repeats the check after each removal. All candidate records and IDs stay in the source file.

## Browse and search

The map opens in **2D** with **Bundled** lines. Select a thick line to see its links. Choose **Original** for separate lines or **3D** to explore papers by year.

Select a paper, a connection, or a group count on a line to open its page. **Paper map** restores the diagram. Browser Back returns to the previous page. Each page has a shareable address, such as `#paper/N3` or `#link/N3-cites-N2`.

Select a numbered square to read the result, assumptions, and evidence. White indicates no correctness check. Dashed gray indicates an inconclusive assessment. Red flags a concern. Dark green means the original result is possibly correct. Light green means the proposed correction is possibly correct under the revised assumptions. Purple requires a passing analytical review with `expert: true`. Blue requires a passed Lean check for theory or a reproducible run for a numerical result. Each check applies only to its claim version.

The five core papers include provisional AI assessments of the recorded results. Each uses `method: "ai_review"` and `purpose: "correctness"`. A pass means the argument appears sound under the listed assumptions. A concern can identify a missing assumption, a proof gap, or a possible counterexample. Open the square to see which issue applies. These checks leave the atlas verdict unchanged. The interior experiment on the Neumann paper has its own assessment and reproducibility record.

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
