module

public import NonLocalLib.Application.I4FifthForward
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# The continuous branch with data only on the closure

Extend by zero off the interior. Boundedness follows from compactness
and the original potential is kept in the weak solution statement.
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
open scoped Classical

theorem local_solution {q p : X → ℝ} {u g f : Data X}
    (h : EqOn q p U) (hu : Solution s U q f u g) : Solution s U p f u g := by
  refine ⟨hu.trace,?_,hu.equation⟩
  filter_upwards [hu.load] with z hz he
  rw [hz he,h he]

-- claim: I4-t1@1
/-- A continuous potential on the compact closure of the domain
needs no global continuity or a priori global bound. -/
theorem from_closed_domain [NeZero n] (hs : 0 < s) (hl : s < 1) (ho : IsOpen U)
    (hu : Bornology.IsBounded U) {q : X → ℝ} (hc : ContinuousOn q (closure U))
    (unique : ∀ u g, Solution s U q 0 u g → u = 0)
    {V : Set X} (hd : Disjoint U W) (he : Disjoint U V) (hv : IsOpen V)
    (hne : V.Nonempty) (f : space s W) (hf : (f : Data X) ≠ 0) :
    ∃ u g, Solution s U q f u g ∧
    (∀ p : X → ℝ, ContinuousOn p U → ∀ v k : Data X, Solution s U p f v k →
      observe s V u = observe s V v → u = v ∧ EqOn q p U) ∧
    (∀ k : Data X, (∀ φ : 𝓢(X,ℂ), Test U φ → Pair k φ = -realize (-s) (laplace s u) φ) →
      ∀ x ∈ U, Tendsto (fun r => average s u k (ball x r)) (𝓝[>] 0) (𝓝 (q x))) := by
  have hco : ContinuousOn q U := hc.mono subset_closure
  obtain ⟨m,hm⟩ := hu.isCompact_closure.exists_bound_of_continuousOn hc
  let p := U.piecewise q (fun _ => 0)
  have hp : Measurable p := hco.measurable_piecewise continuousOn_const ho.measurableSet
  have heq : EqOn p q U := by
    intro z hz
    simp [p,hz]
  have hb : L2Multiplier.Bound (max m 0) (fun x => (p x : ℂ)) := by
    refine ⟨le_max_right _ _,Complex.continuous_ofReal.measurable.comp hp,?_⟩
    intro z
    rw [Complex.norm_real]
    by_cases h : z ∈ U
    · rw [heq h]
      exact (hm z (subset_closure h)).trans (le_max_left _ _)
    simp [p,h]
  have hzero (u g : Data X) (ht : Solution s U p 0 u g) : u = 0 :=
    unique u g (local_solution heq ht)
  obtain ⟨u,g,ht⟩ := forward hs hl ho hu hb hzero f
  have hs' := local_solution heq ht
  exact ⟨u,g,hs',single hs hl ho hd he hv hne f.property hf hs' hco⟩

#print axioms from_closed_domain

end NonLocalLib.Application.I4.Exterior
