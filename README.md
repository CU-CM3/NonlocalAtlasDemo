# Nonlocal Atlas

Nonlocal Atlas is a Vue 3 literature map for exploring papers, citations, and research evidence.

## Update the atlas

Edit [src/data/atlas.json](src/data/atlas.json). Use the existing records as examples.

- A new atlas needs `schemaVersion`, `title`, `scope`, and `papers`. You can omit unused collections.
- Give each paper a unique `id`. Set `cluster` to group papers and `tier` to `core` or `secondary`.
- Use `mapLabel` for a short topic name in the overview. The map uses `shortTitle` if you omit it.
- Link claims with `paperId`. Citation edges point from the citing paper (`from`) to the cited paper (`to`).
- To explain a group connection, add a record to `groupNotes` with an `id`, `visibility`, `title`, `summary`, and `edgeIds`. Each cited edge must connect the same two groups. The map shows the note when all its supporting citations are visible. Otherwise, it describes a visible link.
- Set `visibility` to `"public"` for each published record and every record it references.

A citation in either direction counts once per neighbor when a primary bibliography audit confirms it. The build repeats the check after each removal. All candidate records and IDs stay in the source file.

## Browse and search

Select the paper count to browse mapped papers by group. **Find papers** searches the NonlocalAtlas catalog and excludes the entire published map, even when a filter hides some papers. The build compares normalized DOIs because the two projects can assign the same ID to different papers.

Search and export run in the browser. Only **Check citations** sends map DOIs to Crossref.

## Preview and build

Use Node.js 22.12 or newer.

```sh
npm ci
npm run dev
```

Open the local URL. The page reloads when you save your data.

Run `npm run build` to validate the data and build `dist/`. Use `npm run preview` to check the build.
