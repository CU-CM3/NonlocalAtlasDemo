module

public import NonLocalLib.Application.H3FifthSmallShifts

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Simultaneous control of all observation coordinates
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
namespace Direct
open Spatial Renewal Payoff LimitWalk
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [NormedSpace ℝ E]
    {B : ℝ → E ≃L[ℝ] E} {Y : ℕ → Ω → E} {K : ℝ → E →L[ℝ] E}
    {V : W → E} {A : W → ℝ → E} {η : ℝ≥0∞} {q : ℝ → ℝ}
variable [Fintype I] {z : I → ℝ}
    {G H : Type*} [MeasurableSpace G] [MeasurableSpace H]
    {R : Measure G} {L : Measure H} [IsProbabilityMeasure R] [IsProbabilityMeasure L]
    {N : G → ℝ → ℕ} {J : ℕ → G → ℝ} {U : H → ℝ → ℝ} {b g : ℝ → ℝ}

theorem vectors [Nonempty I]
    (hm : ∀ i, Measurable (Y i)) (hi : iIndepFun Y P)
    (hd : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (hs : SpatialMarginals I P Q B Y A) (hc : ∀ w, IsCadlag (A w))
    (ha' : ∀ t, Measurable (fun w => A w t))
    {u : ℕ → ℝ} (hu : Tendsto u atTop atTop) :
    UniformInProbability P (fun n => vector (I := I) (scaled B Y (u n))) := by
  intro ε he η hη
  obtain ⟨a,ha,hsum⟩ := finite_threshold I hη
  obtain ⟨δ,hδ,hh⟩ := short hm hi hd hs hc ha' hu he ha
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hh] with n hn
  intro x y hxy
  rw [dist_eq_norm] at hxy
  refine (joint_probability he x y).trans_lt ((Finset.sum_le_sum ?_).trans_lt hsum)
  intro i _
  apply (hn (y i) (x i) ?_).le
  rw [abs_sub_comm]
  exact ((pi_norm_lt_iff hδ).mp hxy i).le

#print axioms vectors

end Direct

end NonLocalLib.Application.H3Fifth
