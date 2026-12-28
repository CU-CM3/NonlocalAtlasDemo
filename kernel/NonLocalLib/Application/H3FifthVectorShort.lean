module

public import NonLocalLib.Application.H3FifthVectorClock

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Joint spatial short-increment bounds for all coordinates
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
open Function
namespace LimitWalk
open Spatial Renewal Payoff
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [NormedSpace ℝ E]
    {B : ℝ → E ≃L[ℝ] E} {Y : ℕ → Ω → E} {K : ℝ → E →L[ℝ] E}
    {V : W → E} {A : W → ℝ → E} {η : ℝ≥0∞} {q : ℝ → ℝ}
variable [Fintype I] {z : I → ℝ}
    {G H : Type*} [MeasurableSpace G] [MeasurableSpace H]
    {R : Measure G} {L : Measure H} [IsProbabilityMeasure R] [IsProbabilityMeasure L]
    {N : G → ℝ → ℕ} {J : ℕ → G → ℝ} {U : H → ℝ → ℝ} {b g : ℝ → ℝ}

omit [NormedSpace ℝ E] [SecondCountableTopology E] [BorelSpace E]
    [MeasurableSpace E] [IsProbabilityMeasure P] in
theorem joint_probability {X : Ω → ℝ → E} (he : 0 < ε) (x y : I → ℝ) :
    P {ω | ε < dist (vector X ω x) (vector X ω y)} ≤
      ∑ i : I, P {ω | ε < dist (X ω (x i)) (X ω (y i))} := by
  let B (i : I) := {ω | ε < dist (X ω (x i)) (X ω (y i))}
  refine (measure_mono ?_).trans (measure_iUnion_fintype_le P B)
  intro ω hω
  rw [mem_iUnion]
  by_contra! h
  change ε < dist (vector X ω x) (vector X ω y) at hω
  apply hω.not_ge
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg he.le).mpr
  intro i
  have hi := le_of_not_gt (show ¬ ε < dist (X ω (x i)) (X ω (y i)) from h i)
  rwa [dist_eq_norm] at hi

-- claim: H3-t4-2@1
/-- Journal pp. 630–632. A uniform short-increment estimate for
the spatial walk holds simultaneously on any finite array of coordinates,
including a moving sequence of real operational scales. -/
theorem vector_short [CompleteSpace E] [SecondCountableTopology (E →L[ℝ] E)]
    [ProperSpace (E →L[ℝ] E)]
    (hm : ∀ i, Measurable (Y i)) (hi : iIndepFun Y P)
    (hd : ∀ i, IdentDistrib (Y i) (Y 0) P P) (h : Regular (integer B) K)
    (law : TendstoInDistribution (atOne B Y) atTop V (fun _ => P) Q)
    (hf : Full Q V) {u : ℕ → ℝ} (hu : Tendsto u atTop atTop) :
    UniformInProbability P (fun n => vector (I := I) (scaled B Y (u n))) := by
  intro ε he η hη
  obtain ⟨a,ha,hs⟩ := finite_threshold I hη
  obtain ⟨δ,hδ,hh⟩ := real_short hm hi hd h law hf he ha
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hu.eventually hh] with n hn
  intro x y hxy
  rw [dist_eq_norm] at hxy
  refine (joint_probability he x y).trans_lt ((Finset.sum_le_sum ?_).trans_lt hs)
  intro i _
  apply (hn _ _ ?_).le
  exact (pi_norm_lt_iff hδ).mp hxy i

#print axioms vector_short

end LimitWalk

end NonLocalLib.Application.H3Fifth
