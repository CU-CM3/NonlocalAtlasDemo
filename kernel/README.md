# NonLocalLib

A Lean 4 library for nonlocal analysis and a separate collection of paper-specific proofs.
The library is designed to be imported one mathematical topic at a time.
A paper application can establish a versioned result, one proof step, a model result
or a worked example. A successful build alone cannot establish fidelity to a paper.

## Acknowledgements and provenance

This release uses Lean 4.37.1 and directly imports selected modules from
[Mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf).
The Lake manifest identifies its transitive dependencies. The code in this package
does not vendor the upstream libraries.

We thank the Tau Ceti contributors and the PDEAtlas team for their public Lean work.
Earlier integration sketches used their interfaces. In particular, we studied
[Galerkin orthogonality and Céa estimates](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/NumericalAnalysis/Galerkin/QuasiOptimality.lean),
[Fourier multipliers](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/Analysis/Fourier/Torus/Multiplier.lean)
and [variational solution operators](https://github.com/lean-dojo/PDEAtlas/blob/31093401370ba22116568624ad96f6999631386e/PDE/Analysis/Variational/LaxMilgram.lean).
The cited [Tau Ceti](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/LICENSE)
and [PDEAtlas](https://github.com/lean-dojo/PDEAtlas/blob/31093401370ba22116568624ad96f6999631386e/LICENSE)
versions use Apache 2.0. The released variational proofs build on Mathlib directly.
Neither project is a package dependency of this release. The upstream authors have
no responsibility for our formalizations or paper mappings.

## Build and use

Install Git, Lean via elan, and Node 22.12 or later for the inspection scripts.
Run these commands in the directory containing this README. Allow network access on the first
build for the toolchain, pinned packages, and the Mathlib binary cache.

```sh
lake build NonLocalLib
lake build +NonLocalLib.Application
node scripts/audit.mjs
node --test tests/audit.test.mjs
```

For a client with no paper imports, see [Examples/Client](Examples/Client/Client.lean).
After building the library, run `lake build Client` from that directory.
The example proves the weighted normalization and a frequency estimate for the singular density
`1 / x^2`. It imports just `NonLocalLib.Kernel.Profile`. A separate Lake project can use the
same toolchain and declare a dependency on the directory of this package.

```toml
[[require]]
name = "NonLocalLib"
path = "../NonLocalLib"
```

`import NonLocalLib` provides the reusable library through
[NonLocalLib.Kernel](NonLocalLib/Kernel.lean). A regular `lake build` builds this layer.
[NonLocalLib.Application](NonLocalLib/Application.lean) lists the independent paper files.
For example, `import NonLocalLib.Application.N14` imports a single application.
The application layer can use the reusable library. The reverse direction is checked by the audit. Mathematical assumptions appear in the Lean types,
including assumptions supplied by the caller such as solution regularity, Fourier representation,
or integrability. Read the doc comment, the definitions, and the type before using a proof.

## Reproduce an entry

1. Find its exact Atlas claim ID with version in `targets.json`. The fingerprint fixes the
   recorded paper edition, source, locator, mathematical text, hypotheses, scope, and notation.
2. In `audit.json`, find declarations with that `claim`. There can be more than one.
   Source lines are inclusive and start at 1. For example, build a module with
   `lake build +NonLocalLib.Application.S02Spatial` and open [the file](NonLocalLib/Application/S02Spatial.lean).
3. Run `node scripts/audit.mjs`. The script builds both targets, checks pinned Git revisions
   and tracked dependency changes, imports the compiled modules into Lean, and computes
   transitive axiom sets and local dependencies. It then compares the result with the receipt.
   Only `propext`, `Classical.choice`, and `Quot.sound` are permitted. The browser lists
   visible local declarations used in the type or proof, following internal constants.
   These links are dependencies of Lean code. A citation or proof dependency between papers
   requires a separate reading of the source.

   To limit memory use, pass `--batch-size=250` to inspect at most 250 project modules
   per Lean process. This is the default on Windows. The build is joint, and each process
   imports the same complete environment. A partition changes which modules emit records.
   When a generated name recurs, its proof and type are compared with the first occurrence
   even across partitions. The verifier checks the complete ordered list of modules and
   unchanged input hashes before combining the results. Larger batches use fewer restarts.
   Batch files in `.scratch/batches/` are diagnostic output only. Each new audit starts fresh.

   Public signatures use the exported namespace when Lean renders the type. All modules
   are also imported with their private proof terms. The inspector reads these terms
   to check axioms, dependencies and generated equations, including private declarations.
   An unprintable signature stops the audit.
4. To check the bindings as well, append `--atlas path/to/data/public.json` to the command.
   Use the public data for the same release. The full paper texts are not bundled.
   `--verify-only` checks the stored receipt, source hashes and mappings without running Lean.
   A matching checksum detects changes. It does not authenticate a publisher.

## Inspect three proof paths

- [S12, Theorems 4.10 and 5.6](NonLocalLib/Application/S12InterpolationLocalRates.lean)
  compare the reconstructed displacement with a smooth local solution on a fixed
  neighborhood. Start with the [grid norm](NonLocalLib/Application/S12NormEquivalence.lean)
  and [stability estimates](NonLocalLib/Application/S12InterpolationStability.lean).
  The exact-integration estimate allows independent refinements. The finite sum
  uses a fixed ratio and a reflection-symmetric rule. Both specify which extension
  supplies the exterior values. The Atlas entries are explicit revisions.

- [N3, Theorem 3.10](NonLocalLib/Application/N3Mixed.lean) has two estimates in the original
  coordinates. Read [the row definition](NonLocalLib/Kernel/HalfCoordinates.lean), the
  [Taylor estimates](NonLocalLib/Kernel/HalfTaylor.lean), and the
  [one-sided defect bound](NonLocalLib/Kernel/HalfRow.lean). For a finite-mass kernel,
  [an approximate extremum](NonLocalLib/Kernel/HalfSupremum.lean) suffices for a bounded
  pointwise solution on the open interval. The constant is `8 * (12*A + 1)` when A
  bounds the first derivative of the load and its Lipschitz constant on the specified
  extension. The [other route](NonLocalLib/Kernel/HalfComparison.lean) allows infinite
  interaction mass with different endpoint and continuity requirements. Neither proof
  invokes the expansion in Lemma 3.8. Existence and the transition from weak solutions
  to these pointwise hypotheses are open here.
- [E5](NonLocalLib/Application/E5Semigroup.lean) and [E6](NonLocalLib/Application/E6Semigroup.lean) share
  [extension by density](NonLocalLib/Kernel/ContractiveExtension.lean). On L¹, the norm of the
  positive part is continuous, and adding it in the two orders gives the distance.
  Given a semigroup on bounded integrable data with this directed contraction, the
  library constructs its extension. The paper applications use the semigroup law,
  continuity in time and uniform limits of approximating paths. Constructing each
  original flow from the equation is a separate obligation.

## Interpret the scope

- **Full** means one named theorem covers the recorded statement under the listed
  hypotheses. For a revision, the scope is the revised text. Open the exact edition,
  comparison note, Lean type and proof. Matching the type to the source is a separate
  mathematical review. Other declarations for that result retain their own scopes.

- **Step** covers the stated Lean implication, often under additional conditions or in a
  reduced setting. Check the source to assess whether the hypotheses follow in the paper.
- **Model** covers a related mathematical model. The exact edition or full-text correspondence
  still requires review.
- **Experiment** covers a mathematical property of a worked example. It cannot certify the
  general boundary-value problem.
- Historical counterexamples and internal review notes stay outside the public package.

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

`editions.json` records the exact IDs of reviewed statements and steps.
Its year concerns the cited text, which can predate the year on the paper card.
`sha256` records a known file digest, and `atlasSha256` preserves the digest on the Atlas
paper record. A null digest means the corresponding bytes were unavailable for comparison.
The receipt checks these records and bindings. It does not download or authenticate the PDFs.
An unregistered application defaults to a model even if the catalog has a full-text entry.
Before registering a step, inspect its edition, locator and mathematical scope, then add its
exact versioned ID in sorted order. A later revision requires a separate review.

A full entry also records the primary declaration, an explanation of the correspondence,
the reviewed Git revision, the edition digest and the target and proof fingerprints.
The proof fingerprint covers the checked type, toolchain, package lock and transitive
project sources. Changing a reviewed statement or any of these proof inputs requires a
fresh review before the full status can be retained.

A full record can retain a sorted `models` list of older, related declarations. The primary
declaration alone establishes the displayed result. A name on the model list still describes
a related model, even when the result now has a full proof. The remaining linked declarations
are supporting steps. For a partially verified result with both models and steps, the
`checkedSteps` list identifies just the checked steps. Review each declaration separately
before changing its scope. The Atlas checks these lists against the compiled catalog.

Numerical cards use the reproduction record for the exact experiment. A model or worked
example in this package does not demonstrate that a simulation was reproduced. Its Lean
source is still searchable from the library.

When adding a module, run `node scripts/modules.mjs --write`. To add a new mapping, use a
standalone `-- claim: ID@version` on the line before the theorem's doc comment. State the
scope in that comment and include a following `#print axioms theoremName`. Run
`node scripts/records.mjs path/to/data/public.json --add` and inspect the diff.
Changing an existing mathematical statement requires a new Atlas version and a new review.
After review, regenerate with `node scripts/audit.mjs --write --atlas path/to/data/public.json`
and then run the checks above without `--write`.

### More than one manuscript of a paper

Each result keeps its exact source. In `editions.json` the primary entry
contains the complete proof reviews. Optional `supportingEditions` hold
disjoint sets of step IDs, each with its own year, source URL, version
label and digest fields. They cannot grant full coverage. For N12, the
theory checks refer to the [25 July 2016 manuscript](https://www.osti.gov/servlets/purl/1297917).
The Figure 4 numerical item stays with the 12 July manuscript. A proof
of an algebraic condition does not rerun that numerical experiment.
