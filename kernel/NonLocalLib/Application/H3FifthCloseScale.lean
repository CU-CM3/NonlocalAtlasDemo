module

public import NonLocalLib.Application.H3FifthLargeSet

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Uniformity of the limiting matrices on bounded scale intervals
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
namespace Variation
open Spatial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ → E ≃L[ℝ] E} {K : ℝ → E →L[ℝ] E} {n m L : ℕ} {C d a : ℝ}

theorem nearby (h : ContinuousOn K (Ici 1)) (hC : 1 ≤ C) (ha : 0 < a) :
    ∃ d ∈ Ioc (0:ℝ) 1, ∀ r ∈ Icc (1:ℝ) C, ∀ t ∈ Icc (1:ℝ) (1+d),
      ‖K (r*t)-K r‖ < a := by
  have hh := isCompact_Icc.uniformContinuousOn_of_continuous
    (h.mono (Icc_subset_Ici_self : Icc (1:ℝ) (2*C) ⊆ Ici 1))
  obtain ⟨u,hu,hb⟩ := Metric.uniformContinuousOn_iff.mp hh a ha
  have hp := zero_lt_one.trans_le hC
  let d := min 1 (u/2/C)
  have hd : d ≤ 1 := min_le_left _ _
  refine ⟨d,⟨by unfold d; positivity,hd⟩,?_⟩
  intro r hr t ht
  have hr' := zero_lt_one.trans_le hr.1
  have ht' : t ≤ 2 := by linarith [ht.2]
  have h₁ : r*t ∈ Icc (1:ℝ) (2*C) :=
    ⟨one_le_mul_of_one_le_of_one_le hr.1 ht.1,by
      rw [mul_comm]
      exact mul_le_mul ht' hr.2 hr'.le zero_le_two⟩
  have h₂ : r ∈ Icc (1:ℝ) (2*C) := ⟨hr.1,by linarith [hr.2]⟩
  rw [← dist_eq_norm]
  apply hb _ h₁ _ h₂
  rw [Real.dist_eq,show r*t-r = r*(t-1) by ring,abs_mul,
    abs_of_pos hr',abs_of_nonneg (sub_nonneg.mpr ht.1)]
  have h₃ : t-1 ≤ u/2/C := (by linarith [ht.2] : t-1 ≤ d).trans (min_le_right _ _)
  have h₄ := mul_le_mul hr.2 h₃ (sub_nonneg.mpr ht.1) hp.le
  rw [mul_div_cancel₀ _ hp.ne'] at h₄
  exact h₄.trans_lt (half_lt_self hu)

#print axioms nearby

end Variation

end NonLocalLib.Application.H3Fifth
