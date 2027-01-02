module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Convex.Topology
public import NonLocalLib.Kernel.PowerMinimumGap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A uniform scalar midpoint estimate at every exponent above one
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.PowerMinimum

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {p x y ε C : ℝ}

theorem unit (hp : 1 < p) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, 1 ≤ ε* |z|^p + C*gap p z (z-1) := by
  have hp' := zero_lt_one.trans hp
  obtain ⟨R,hR,h⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((tendsto_rpow_atTop hp').eventually (eventually_ge_atTop ε⁻¹))).exists
  obtain ⟨a,_,ha⟩ := (isCompact_Icc (a := -R) (b := R)).exists_isMinOn
    ⟨0,neg_nonpos.mpr hR.le,hR.le⟩ (continuous_gap hp).continuousOn
  have h₀ : 0 < gap p a (a-1) := gap_pos hp (by linarith)
  refine ⟨_,inv_pos.mpr h₀,fun z => ?_⟩
  by_cases hz : |z| ≤ R
  · have h₁ : 1 ≤ (gap p a (a-1))⁻¹ * gap p z (z-1) := by
      rw [le_inv_mul_iff₀ h₀,mul_one]
      exact ha (abs_le.mp hz)
    exact h₁.trans (le_add_of_nonneg_left (by positivity))
  · have h₁ := le_trans h (Real.rpow_le_rpow hR.le (le_of_not_ge hz) hp'.le)
    have h₂ : 1 ≤ ε * |z|^p := by rwa [← inv_mul_le_iff₀ he,mul_one]
    exact h₂.trans (le_add_of_nonneg_right (mul_nonneg (inv_pos.mpr h₀).le (gap_nonneg hp _ _)))

theorem pointwise (hp : 1 < p) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, |x-y|^p ≤ ε* |x|^p + C*gap p x y := by
  obtain ⟨K,hK,h⟩ := unit hp he
  refine ⟨K,hK,fun x y => ?_⟩
  by_cases hxy : x = y
  · rw [hxy,sub_self,abs_zero,Real.zero_rpow (by linarith : p ≠ 0)]
    exact add_nonneg (by positivity) (mul_nonneg hK.le (gap_nonneg hp _ _))
  have hd := sub_ne_zero.mpr hxy
  have hd' := abs_pos.mpr hd
  have h₀ := h (x/(x-y))
  rw [gap,show x/(x-y)-1 = y/(x-y) by field_simp; ring,
    show (x/(x-y)+y/(x-y))/2 = ((x+y)/2)/(x-y) by ring] at h₀
  have hv (w : ℝ) : |w/(x-y)|^p = |w|^p / |x-y|^p := by
    rw [abs_div,Real.div_rpow (abs_nonneg _) hd'.le]
  simp only [hv] at h₀
  have hi := mul_le_mul_of_nonneg_right h₀ (Real.rpow_pos_of_pos hd' p).le
  rw [one_mul] at hi
  apply hi.trans_eq
  unfold gap
  field_simp

end NonLocalLib.Kernel.PowerMinimum
