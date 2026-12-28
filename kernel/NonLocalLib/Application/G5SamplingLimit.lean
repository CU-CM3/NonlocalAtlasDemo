module

public import NonLocalLib.Kernel.EmpiricalEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Graph variation on a fixed sample outcome -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G5.SamplingLimit
open MeasureTheory Filter Topology NonLocalLib.Kernel.RadialGraph

open scoped ENNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {μ : Measure X} [IsProbabilityMeasure μ]
    {ν : ℕ → Measure X} [∀ n, IsProbabilityMeasure (ν n)]
    {η : ℝ → ℝ} {d p : ℕ} {ε : ℕ → ℝ}

/- The 2014 CMU deposit (10.1184/R1/6477140.v1), pp. 3–4, has the same
radial conditions and graph formulas here. The deposited PDF has a
different digest from the registered manuscript. The continuum and
matching results are not taken as verified for the registered text. -/

-- claim: G5-t1-1@1
/-- Theorem 1.1, deterministic transfer step for general radial
profiles. Take the continuum lower bound and recovery at arbitrary
vanishing scales and a family of transporting maps with o(ε) error.
The graph recovery values are explicitly constructed by averaging
over cells. The BV continuum formula and random matching are inputs. -/
theorem variation (h : Profile η) (S : Sampling μ ν ε) {G : (X → ℝ) → ℝ≥0∞}
    (H : LocalLimit μ η d 1 G) :
    SampleLimit 1 S (fun n => energy η (ν n) d 1 (ε n)) G :=
  H.discrete h le_rfl S

-- claim: G5-t1-2@1
/-- Theorem 1.2. From continuum compactness extract a subsequence of
the pullbacks strongly convergent in L¹, for every subsequence of a
bounded family on the cloud. Includes nonconstant and discontinuous
radial profiles. Continuum compactness and matching remain inputs. -/
theorem variation_compact (h : Profile η) (S : Sampling μ ν ε)
    (H : LocalCompact μ η d 1) :
    SampleCompact 1 S (fun n => energy η (ν n) d 1 (ε n)) :=
  H.discrete h S

-- claim: G5-t1-1@1
/-- Formula (4) on a finite cloud, with the full ordered-pair sum,
the sample probability normalization and the radial scaling. -/
theorem ordered {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {x : I → X} {r : ℝ} {v : X → ℝ}
    (h : Profile η) (d : ℕ) (hr : 0 < r)
    (H : MeasurePreserving x (equalMass I) μ) (hv : MemLp v 1 μ) :
    energy η μ d 1 r v =
      (∑ i, ∑ j, weight η d r x i j * ‖v (x i)-v (x j)‖) /
        ((Fintype.card I:ℝ)^2 * r) := by
  simpa using h.empirical_energy (p := 1) (v := v) d hr H (by simpa using hv)

#print axioms ordered
#print axioms variation
#print axioms variation_compact
end NonLocalLib.Application.G5.SamplingLimit
