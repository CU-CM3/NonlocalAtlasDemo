# NonlocalKernel

A Lean 4 library for nonlocal analysis and a separate collection of paper-specific proofs.
The library is designed to be imported one mathematical topic at a time.
An application records one implication, special case, model, example, or obstruction at a time.
A successful build alone says nothing about the equivalence of these statements to an entire paper.

## Build and use

Install Git, Lean via elan, and Node 22.12 or later for the inspection scripts.
Run these commands in the directory containing this README. Allow network access on the first
build for the toolchain, pinned packages, and the Mathlib binary cache.

```sh
lake build NonlocalKernel
lake build Applications
node scripts/audit.mjs
node --test tests/audit.test.mjs
```

For a client with no paper imports, see [Examples/Client](Examples/Client/Client.lean).
After building the library, run `lake build Client` from that directory.
The example proves the weighted normalization and a frequency estimate for the singular density
`1 / x^2`. It imports just `NonlocalKernel.Profile`. A separate Lake project can use the
same toolchain and declare a dependency on the directory of this package.

```toml
[[require]]
name = "NonlocalKernel"
path = "../NonlocalKernel"
```

The files [NonlocalKernel.lean](NonlocalKernel.lean) and [Applications.lean](Applications.lean)
list the reusable modules and the paper applications, respectively. A regular `lake build`
builds the library. The applications have their own build target. They may depend on the
library, never the other way around. Mathematical assumptions appear in the Lean types,
including assumptions supplied by the caller such as solution regularity, Fourier representation,
or integrability. Read the doc comment, the definitions, and the type before using a proof.

## Reproduce an entry

1. Find its exact Atlas claim ID with version in `targets.json`. The fingerprint fixes the
   recorded paper edition, source, locator, mathematical text, hypotheses, scope, and notation.
2. In `audit.json`, find declarations with that `claim`. There can be more than one.
   Source lines are inclusive and start at 1. For example, build a module with
   `lake build Applications.S02Spatial` and open [the file](Applications/S02Spatial.lean).
3. Run `node scripts/audit.mjs`. The script builds both targets, checks pinned Git revisions
   and tracked dependency changes, imports the compiled modules into Lean, and computes
   transitive axiom sets and local dependencies. It then compares the result with the receipt.
   Only `propext`, `Classical.choice`, and `Quot.sound` are permitted. The browser lists
   visible local declarations used in the type or proof, following internal constants.
   These links are dependencies of Lean code. A citation or proof dependency between papers
   requires a separate reading of the source.
4. To check the bindings as well, append `--atlas path/to/data/public.json` to the command.
   Use the public data for the same release. The full paper texts are not bundled.
   `--verify-only` checks the stored receipt, source hashes and mappings without running Lean.
   A matching checksum detects changes. It does not authenticate a publisher.

## Interpret the scope

- **Step** covers the stated Lean implication, often under additional conditions or in a
  reduced setting. Check the source to assess whether the hypotheses follow in the paper.
- **Model** covers a related mathematical model. The exact edition or full-text correspondence
  still requires review.
- **Experiment** covers a mathematical property of a worked example. It cannot certify the
  general boundary-value problem.
- **Counterexample** proves a construction for specified quantifiers and assumptions. Inspect
  these carefully before interpreting the result for other formulations.

Unmapped helper lemmas and provisional models have no Atlas claim status. Paper reviews and
verdicts are maintained separately. An absent mapping is a gap in this release, with no
inference about truth or falsity.

## Versions and maintenance

The toolchain and the nine package revisions in `lake-manifest.json` are fixed.
Lean and Mathlib are at v4.37.1. The library imports selected Mathlib modules and uses their
transitive dependencies through Lake. No third-party library tree or paper PDF is included.
Keep a working baseline as long as it meets the requirements. For a coordinated update, review
the pins and provenance, rerun both builds, the external client and the inspection, then check
the statement and evidence changes before replacing the receipt.

When adding a module, run `node scripts/modules.mjs --write`. To add a new mapping, use a
standalone `-- claim: ID@version` on the line before the theorem's doc comment. State the
scope in that comment and include a following `#print axioms theoremName`. Run
`node scripts/records.mjs path/to/data/public.json --add` and inspect the diff.
Changing an existing mathematical statement requires a new Atlas version and a new review.
After review, regenerate with `node scripts/audit.mjs --write --atlas path/to/data/public.json`
and then run the checks above without `--write`.
