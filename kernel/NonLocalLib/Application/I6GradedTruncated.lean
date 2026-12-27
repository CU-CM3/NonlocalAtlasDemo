module

public import NonLocalLib.Application.I6GradedPrimitive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A normalized separated solution on a finite cylinder
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open NonLocalLib.Kernel.Extension
variable {s m a b y : ℝ}
variable {Y : ℝ}


def divisor (s m Y : ℝ) := m ^ s * primitive s m Y + (constant s)⁻¹

def value (s m Y y : ℝ) := mode s m y * (primitive s m Y - primitive s m y) / divisor s m Y

def current (s m Y y : ℝ) :=
  (boundary s m y * (primitive s m Y - primitive s m y) + (mode s m y)⁻¹) / divisor s m Y

theorem divisor_pos (hs : s ∈ Ioo (0:ℝ) 1) (hm : 0 < m) (hY : 0 ≤ Y) :
    0 < divisor s m Y :=
  add_pos_of_nonneg_of_pos (mul_nonneg (Real.rpow_nonneg hm.le _) (primitive_nonneg hs hm hY))
    (inv_pos.mpr (constant_pos hs))

theorem value_top (s m Y : ℝ) : value s m Y Y = 0 := by simp [value]

theorem current_bottom (hs : s ∈ Ioo (0:ℝ) 1) (hm : 0 < m) (hY : 0 ≤ Y) :
    current s m Y 0 = constant s := by
  have hd := constant_pos hs
  unfold current boundary
  rw [mode_value hs.1, mode_value (complement hs).1, primitive_zero,div_eq_iff (divisor_pos hs hm hY).ne']
  unfold divisor
  field_simp
  ring

theorem value_cont (hs : s ∈ Ioo (0:ℝ) 1) (hm : 0 < m) (hY : 0 ≤ Y) :
    ContinuousOn (value s m Y) (Icc 0 Y) :=
  (((continuous_mode hs hm).mono Icc_subset_Ici_self).mul
    (continuousOn_const.sub (primitive_cont hs hm hY))).div_const _

theorem current_cont (hs : s ∈ Ioo (0:ℝ) 1) (hm : 0 < m) (hY : 0 ≤ Y) :
    ContinuousOn (current s m Y) (Icc 0 Y) :=
  ((((boundary_cont hs hm).mono Icc_subset_Ici_self).mul
    (continuousOn_const.sub (primitive_cont hs hm hY))).add
      (((continuous_mode hs hm).mono Icc_subset_Ici_self).inv₀
        fun x _ => (positive_mode hs.1 hm x).ne')).div_const _

theorem value_slope (hs : s ∈ Ioo (0:ℝ) 1) (hm : 0 < m) (hy : 0 < y) :
    HasDerivAt (value s m Y) (-(y ^ (2*s-1) * current s m Y y)) y := by
  have h := positive_mode hs.1 hm y
  unfold value
  convert ((mode_slope hs hm hy).mul
    ((primitive_slope hs hm hy).const_sub (primitive s m Y))).div_const (divisor s m Y) using 1
  unfold current density
  rw [← mul_div_assoc,← neg_div]
  congr 1
  field_simp
  ring

theorem current_slope (hs : s ∈ Ioo (0:ℝ) 1) (hm : 0 < m) (hy : 0 < y) :
    HasDerivAt (current s m Y) (-(m * y ^ (1-2*s) * value s m Y y)) y := by
  have h := positive_mode hs.1 hm y
  unfold current
  convert (((boundary_deriv hs hm hy).mul
    ((primitive_slope hs hm hy).const_sub (primitive s m Y))).add
      ((mode_slope hs hm hy).inv h.ne')).div_const (divisor s m Y) using 1
  unfold value density
  rw [← mul_div_assoc,← neg_div]
  congr 1
  ring

end NonLocalLib.Application.I6.Graded
