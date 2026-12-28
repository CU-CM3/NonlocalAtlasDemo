module

public import NonLocalLib.Application.I4FifthSingle
public import NonLocalLib.Kernel.SobolevPhysical
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Dirichlet data for the single-measurement problem

Construct the state and its physical load from nonresonance on compact
interior tests. The pairing uses the sign of the differential equation.
The continuous potential is recovered on a nonempty measurement patch.
-/

@[expose] public section
noncomputable section
open MeasureTheory FourierTransform TemperedDistribution Real Set Filter Topology
open scoped SchwartzMap ComplexConjugate ENNReal
namespace NonLocalLib.Application.I4.Exterior
open NonLocalLib.Kernel RadialDerivative FractionalObservation I3.Moment I3.Exterior Optimality

variable {n : ℕ} {s : ℝ}
local notation "X" => Space n
variable {U W : Set (Space n)}

open Metric

theorem forward (hs : 0 < s) (hl : s < 1) (ho : IsOpen U)
    (hu : Bornology.IsBounded U) {q : X → ℝ} {m : ℝ}
    (hq : L2Multiplier.Bound m (fun x => (q x : ℂ)))
    (unique : ∀ u g, Solution s U q 0 u g → u = 0) (f : space s W) :
    ∃ u g, Solution s U q f u g := by
  let Q := L2Multiplier.op (volume : Measure X) m (fun x => (q x : ℂ))
  have b : Function.Bijective (dirichlet s U Q) := by
    apply solvable_by_tests hs hl ho.measurableSet (hu.measure_lt_top (μ := volume)).ne
    intro u h
    apply Subtype.ext
    apply unique u (Q (field s u))
    refine ⟨by simp [Trace],?_,h⟩
    filter_upwards [hq.apply_ae (field s u)] with x hx _
    exact hx.trans Complex.real_smul.symm
  let y := extension W b f
  have he : interior s U Q y = 0 := solves b f
  refine ⟨y,Q (restrictField s U y),trace b f,?_,fun _ h =>
    test_equation hs.le ho.measurableSet he h⟩
  filter_upwards [hq.apply_ae (restrictField s U y),cut_ae ho.measurableSet (field s y)]
    with z hz h hz'
  change Q (restrictField s U y) z = (q z : ℂ) * restrictField s U y z at hz
  change restrictField s U y z = _ at h
  rw [hz,h,ite_eq_left hz',Complex.real_smul]

-- claim: I4-t1@1
/-- The continuous-potential part on a nonempty exterior observation set.
Construct the state, prove uniqueness of the potential from a single
measurement and identify its values by a limit of local averages. -/
theorem continuous_recovery [NeZero n] (hs : 0 < s) (hl : s < 1) (ho : IsOpen U)
    (hu : Bornology.IsBounded U) {q : X → ℝ} {m : ℝ}
    (hq : L2Multiplier.Bound m (fun x => (q x : ℂ))) (hc : ContinuousOn q U)
    (unique : ∀ u g, Solution s U q 0 u g → u = 0)
    {V : Set X} (hd : Disjoint U W) (he : Disjoint U V) (hv : IsOpen V)
    (hne : V.Nonempty) (f : space s W) (hf : (f : Data X) ≠ 0) :
    ∃ u g, Solution s U q f u g ∧
    (∀ p : X → ℝ, ContinuousOn p U → ∀ v k : Data X, Solution s U p f v k →
      observe s V u = observe s V v → u = v ∧ EqOn q p U) ∧
    (∀ k : Data X, (∀ φ : 𝓢(X,ℂ), Test U φ → Pair k φ = -realize (-s) (laplace s u) φ) →
      ∀ x ∈ U, Tendsto (fun r => average s u k (ball x r)) (𝓝[>] 0) (𝓝 (q x))) := by
  obtain ⟨u,g,ht⟩ := forward hs hl ho hu hq unique f
  exact ⟨u,g,ht,single hs hl ho hd he hv hne f.property hf ht hc⟩

#print axioms continuous_recovery

end NonLocalLib.Application.I4.Exterior
