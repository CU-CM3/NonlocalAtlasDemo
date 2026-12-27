module

public import NonLocalLib.Application.I6GradedTruncatedBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounds independent of the eigenvalue and of the upper boundary
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open NonLocalLib.Kernel.Extension
variable {s m a b y : ℝ}
variable {Y : ℝ}


def slope (s m Y y : ℝ) := -(y ^ (2*s-1) * current s m Y y)

def curvature (s m Y y : ℝ) :=
  m * value s m Y y - (2*s-1) * y^(2*s-2) * current s m Y y

theorem slope_deriv (hs : s ∈ Ioo (0:ℝ) 1) (hm : 0 < m) (hy : 0 < y) :
    HasDerivAt (slope s m Y) (curvature s m Y y) y := by
  have cancel : y ^ (2*s-1) * y ^ (1-2*s) = 1 := by
    rw [← Real.rpow_add hy,show 2*s-1+(1-2*s)=0 by ring,Real.rpow_zero]
  unfold slope
  convert ((Real.hasDerivAt_rpow_const (p:=2*s-1) (Or.inl hy.ne')).mul
    (current_slope hs hm hy)).neg using 1
  rw [show 2*s-1-1=2*s-2 by ring]
  unfold curvature
  linear_combination -m * value s m Y y * cancel

theorem vertical_pos (hs : s ∈ Ioo (0:ℝ) 1) : 0 < verticalConstant s := by
  have hd := constant_pos hs
  have hg := Real.Gamma_pos_of_pos hs.1
  unfold verticalConstant
  positivity

theorem curvature_bound (hs : s ∈ Ioo (0:ℝ) 1) (hm : 0 < m) (hy : y ∈ Ioc 0 Y) :
    |curvature s m Y y| ≤ verticalConstant s * y ^ (2*s-2) := by
  have h := Ioc_subset_Icc_self hy
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (mul_nonneg hm.le (value_nonneg hs hm h)), abs_mul, abs_mul,
    abs_of_pos (current_pos hs hm h), abs_of_nonneg (Real.rpow_nonneg hy.1.le _)]
  apply (add_le_add (mass_le hs hm hy) (mul_le_mul_of_nonneg_left (current_le hs hm h)
    (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hy.1.le (2*s-2))))).trans_eq
  unfold verticalConstant
  ring

theorem near_bottom (hs : s ∈ Ioo (0:ℝ) 1) (hm : 0 < m) (hy : y ∈ Icc 0 Y) :
    value s m Y 0 - value s m Y y ≤ constant s / (2*s) * y^(2*s) := by
  have hY := hy.1.trans hy.2
  have ht : 0 < 2*s := by linarith [hs.1]
  let F (x : ℝ) := value s m Y x + constant s / (2*s) * x^(2*s)
  have D (x : ℝ) (hx : 0 < x) : HasDerivAt F (x^(2*s-1) * (constant s - current s m Y x)) x := by
    unfold F
    convert (value_slope hs hm hx).add
      ((Real.hasDerivAt_rpow_const (p:=2*s) (Or.inl hx.ne')).const_mul (constant s / (2*s))) using 1
    field_simp [hs.1.ne']
    ring
  have mono : MonotoneOn F (Icc 0 Y) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) ((value_cont hs hm hY).add
      (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ => Or.inr ht.le)))
    · rw [interior_Icc]
      exact fun x hx => (D x hx.1).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro x hx
    change 0 ≤ deriv F x
    rw [(D x hx.1).deriv]
    exact mul_nonneg (Real.rpow_nonneg hx.1.le _)
      (sub_nonneg.mpr (current_le hs hm (Ioo_subset_Icc_self hx)))
  have h := mono (left_mem_Icc.mpr hY) hy hy.1
  unfold F at h
  rw [Real.zero_rpow ht.ne', mul_zero,add_zero] at h
  linarith

end NonLocalLib.Application.I6.Graded
