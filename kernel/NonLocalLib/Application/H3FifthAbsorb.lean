module

public import NonLocalLib.Application.H3FifthOverlap

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Absorption estimate for nearby matrix ratios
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

theorem absorption {S T R : E →L[ℝ] E} (ha : 0 < a) (ha' : a ≤ 1/4)
    (hc : ‖S‖ ≤ C) (ht : ‖T - ContinuousLinearMap.id ℝ E‖ ≤ 2*a)
    (hr : ‖T.comp R - S‖ ≤ 2*a) :
    ‖R-S‖ ≤ 4*a*(C+1) := by
  have ht' : ‖R - T.comp R‖ ≤ 2*a*‖R‖ := by
    have he : R - T.comp R = (ContinuousLinearMap.id ℝ E - T).comp R := by ext; rfl
    rw [he]
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    rw [norm_sub_rev]
    exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
  have h₁ := (norm_sub_le_norm_sub_add_norm_sub R (T.comp R) S).trans (add_le_add ht' hr)
  have h₂ := (norm_le_norm_sub_add R S).trans (add_le_add le_rfl hc)
  have h₃ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 2*a)
  nlinarith [mul_le_mul_of_nonneg_right ha' (norm_nonneg (R-S))]

theorem identity (B : ℝ → E ≃L[ℝ] E) (hm : 0 < m) (n : ℕ) (t : ℝ) :
    (atScale B n t).comp (ratio (fun n => B n) n m) =
      atScale B m ((n:ℝ)/m*t) := by
  ext x
  have he : (n:ℝ)/m*t*m = t*n := by
    rw [mul_right_comm,div_mul_cancel₀ _ (by positivity),mul_comm]
  change B (t*n) ((B n).symm (B n ((B m).symm x))) =
    B ((n:ℝ)/m*t*m) ((B m).symm x)
  rw [ContinuousLinearEquiv.symm_apply_apply,he]

#print axioms absorption

end Variation

end NonLocalLib.Application.H3Fifth
