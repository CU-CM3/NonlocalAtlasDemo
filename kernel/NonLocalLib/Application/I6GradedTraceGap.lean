module

public import NonLocalLib.Application.I6GradedTruncatedBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ordering the infinite and finite boundary responses
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open NonLocalLib.Kernel.Extension
variable {s m a b y : ℝ}
variable {Y : ℝ}


def fluxDifference (s m Y y : ℝ) := current s m Y y - constant s * mode (1-s) m y

theorem larger_current (hs : s ∈ Ioo (0:ℝ) 1) (hm : 0 < m) (hy : y ∈ Icc 0 Y) :
    0 ≤ fluxDifference s m Y y := by
  have hY := hy.1.trans hy.2
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt (fluxDifference s m Y)
      (m*x^(1-2*s)*(free s m x - value s m Y x)) x := by
    unfold fluxDifference
    convert (current_slope hs hm hx).sub (free_flux hs hm hx) using 1
    ring
  have mono : MonotoneOn (fluxDifference s m Y) (Icc 0 Y) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact (current_cont hs hm hY).sub (continuousOn_const.mul
        ((continuous_mode (complement hs) hm).mono Icc_subset_Ici_self))
    · rw [interior_Icc]
      exact fun x hx => (hd x hx.1).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro x hx
    rw [(hd x hx.1).deriv]
    exact mul_nonneg (mul_nonneg hm.le (Real.rpow_nonneg hx.1.le _))
      (sub_nonneg.mpr (value_le_free hs hm (Ioo_subset_Icc_self hx)))
  have h := mono (left_mem_Icc.mpr hY) hy hy.1
  simpa only [fluxDifference,current_bottom hs hm hY,mode_value (complement hs).1,mul_one,sub_self] using h

theorem trace_difference (hs : s ∈ Ioo (0:ℝ) 1) (hm : 0 < m) (hY : 0 ≤ Y) :
    1 / m^s - value s m Y 0 ∈ Icc 0 (free s m Y) := by
  have h0 : free s m 0 = 1/m^s := by rw [free,mode_value hs.1]
  rw [← h0]
  refine ⟨sub_nonneg.mpr (value_le_free hs hm (left_mem_Icc.mpr hY)),?_⟩
  let f (x : ℝ) := free s m x - value s m Y x
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt f (x^(2*s-1) * fluxDifference s m Y x) x := by
    unfold f fluxDifference
    convert (free_slope hs hm hx).sub (value_slope hs hm hx) using 1
    ring
  have mono : MonotoneOn f (Icc 0 Y) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact (((continuous_mode hs hm).mono Icc_subset_Ici_self).div_const _).sub
        (value_cont hs hm hY)
    · rw [interior_Icc]
      exact fun x hx => (hd x hx.1).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro x hx
    rw [(hd x hx.1).deriv]
    exact mul_nonneg (Real.rpow_nonneg hx.1.le _) (larger_current hs hm (Ioo_subset_Icc_self hx))
  simpa only [f,value_top,sub_zero] using mono (left_mem_Icc.mpr hY) (right_mem_Icc.mpr hY) hY

end NonLocalLib.Application.I6.Graded
