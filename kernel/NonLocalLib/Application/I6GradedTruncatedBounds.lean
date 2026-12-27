module

public import NonLocalLib.Application.I6GradedTruncated
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positivity and comparison for the truncated mode
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open NonLocalLib.Kernel.Extension
variable {s m a b y : ℝ}
variable {Y : ℝ}


theorem value_nonneg (hs : s ∈ Ioo (0:ℝ) 1) (hm : 0 < m) (hy : y ∈ Icc 0 Y) :
    0 ≤ value s m Y y :=
  div_nonneg (mul_nonneg (positive_mode hs.1 hm y).le
    (sub_nonneg.mpr (primitive_mono hs hm hy.1 (hy.1.trans hy.2) hy.2)))
    (divisor_pos hs hm (hy.1.trans hy.2)).le

theorem current_pos (hs : s ∈ Ioo (0:ℝ) 1) (hm : 0 < m) (hy : y ∈ Icc 0 Y) :
    0 < current s m Y y := by
  apply div_pos _ (divisor_pos hs hm (hy.1.trans hy.2))
  exact add_pos_of_nonneg_of_pos (mul_nonneg (boundary_pos hs hm y).le
    (sub_nonneg.mpr (primitive_mono hs hm hy.1 (hy.1.trans hy.2) hy.2)))
      (inv_pos.mpr (positive_mode hs.1 hm y))

theorem value_le_free (hs : s ∈ Ioo (0:ℝ) 1) (hm : 0 < m) (hy : y ∈ Icc 0 Y) :
    value s m Y y ≤ free s m y := by
  unfold value free
  rw [div_le_div_iff₀ (divisor_pos hs hm (hy.1.trans hy.2)) (Real.rpow_pos_of_pos hm _),
    mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (positive_mode hs.1 hm y).le
  unfold divisor
  rw [mul_comm (_ - _)]
  exact (mul_le_mul_of_nonneg_left (sub_le_self _ (primitive_nonneg hs hm hy.1))
    (Real.rpow_nonneg hm.le _)).trans (le_add_of_nonneg_right (inv_nonneg.mpr (constant_pos hs).le))

theorem value_anti (hs : s ∈ Ioo (0:ℝ) 1) (hm : 0 < m) (hY : 0 ≤ Y) :
    AntitoneOn (value s m Y) (Icc 0 Y) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (value_cont hs hm hY)
  · rw [interior_Icc]
    exact fun x hx => (value_slope hs hm hx.1).differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro x hx
  rw [(value_slope hs hm hx.1).deriv]
  exact neg_nonpos.mpr (mul_nonneg (Real.rpow_nonneg hx.1.le _)
    (current_pos hs hm (Ioo_subset_Icc_self hx)).le)

theorem current_anti (hs : s ∈ Ioo (0:ℝ) 1) (hm : 0 < m) (hY : 0 ≤ Y) :
    AntitoneOn (current s m Y) (Icc 0 Y) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (current_cont hs hm hY)
  · rw [interior_Icc]
    exact fun x hx => (current_slope hs hm hx.1).differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro x hx
  rw [(current_slope hs hm hx.1).deriv]
  exact neg_nonpos.mpr (mul_nonneg (mul_nonneg hm.le (Real.rpow_nonneg hx.1.le _))
    (value_nonneg hs hm (Ioo_subset_Icc_self hx)))

theorem current_le (hs : s ∈ Ioo (0:ℝ) 1) (hm : 0 < m) (hy : y ∈ Icc 0 Y) :
    current s m Y y ≤ constant s := by
  have h := hy.1.trans hy.2
  rw [← current_bottom hs hm h]
  exact current_anti hs hm h (left_mem_Icc.mpr h) hy hy.1

theorem mass_le (hs : s ∈ Ioo (0:ℝ) 1) (hm : 0 < m) (hy : y ∈ Ioc 0 Y) :
    m * value s m Y y ≤ ((4:ℝ) ^ (1-s) / Real.Gamma s) * y ^ (2*s-2) := by
  apply (mul_le_mul_of_nonneg_left (value_le_free hs hm (Ioc_subset_Icc_self hy)) hm.le).trans
  rw [free,← mul_div_assoc,div_le_iff₀ (Real.rpow_pos_of_pos hm s),mul_right_comm]
  exact mode_decay hs hm hy.1

end NonLocalLib.Application.I6.Graded
