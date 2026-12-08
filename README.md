# Nonlocal Atlas

Nonlocal Atlas is an interactive literature map for nonlocal diffusion, its discretization, and its local limits. It connects 5 core papers and 10 related papers with 90 records of mathematical results and research contributions. Open a paper card to see the version used, the assumptions behind a result, its location in the source, and its review status. [Atlas data](data/atlas.json)

## Explore the atlas

For a local preview, run `npm start` in the project folder. Open the preview address printed in the terminal.

- The map opens with all 15 papers grouped by research area. Select a group title to fold or expand its papers.
- Open **?** for search, filters, and the connection legend. Choose **Core (5)** to see the five core papers. Select a connection to read its rationale and sources.
- Open a paper to read its overview, source results, and review evidence side by side. The site includes MathJax and renders formulas locally. In the N3 experiment, change the number of quadrature points to compare the errors of two midpoint rules.
- Open **?**, then **Paper search**, to inspect the saved search. Running a new search sends the keywords and date range to Crossref. Checking citations queries Crossref for the papers’ DOIs.

The papers and the versions used in the atlas all date to 2021 or earlier. The numerical experiment tests an operator approximation at one interior point. The proofs of the source theorems still await independent verification.
