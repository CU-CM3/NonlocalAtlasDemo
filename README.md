# Nonlocal Atlas

Nonlocal Atlas is a Vue 3 literature map for exploring papers, citations, and research evidence.

## Update the atlas

Edit [src/data/atlas.json](src/data/atlas.json). Use the existing records as examples.

- A new atlas needs `schemaVersion`, `title`, `scope`, and `papers`. You can omit unused collections.
- Give each paper a unique `id`. Set `cluster` to group papers and `tier` to `core` or `secondary`.
- Link claims with `paperId`. Citation edges point from the citing paper (`from`) to the cited paper (`to`).
- Set `visibility` to `"public"` for each published record and every record it references.

Live searches send keywords and the publication cutoff to Crossref. Citation checks send paper DOIs.

## Preview and build

Use Node.js 22.12 or newer.

```sh
npm ci
npm run dev
```

Open the local URL. The page reloads when you save your data.

Run `npm run build` to validate the data and build `dist/`. Use `npm run preview` to check the build.
