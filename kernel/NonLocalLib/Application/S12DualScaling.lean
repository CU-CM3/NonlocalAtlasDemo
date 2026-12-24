module

public import NonLocalLib.Application.S12DualPairings
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# S12 · Rescaling the dual functional to the physical grid
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set MeasureTheory Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

def dualFactor (h x : ℝ) (k : ℤ) := testCell (x/h-k)

theorem changeCell {h : ℝ} (hh : 0 < h) (k : ℤ) (F : ℝ → ℝ) :
    (∫ x : ℝ, F (x/h-k)) = h * ∫ t : ℝ, F t := by
  have z := Measure.integral_comp_smul_of_nonneg volume (fun t : ℝ => F (t-k))
    h⁻¹ (hR := inv_nonneg.mpr hh.le)
  rw [integral_sub_right_eq_self F, Module.finrank_self, pow_one, inv_inv, smul_eq_mul] at z
  simp only [smul_eq_mul, mul_comm h⁻¹, ← div_eq_mul_inv] at z
  exact z

theorem pair_factor {h : ℝ} (hh : 0 < h) (k l : ℤ) :
    (∫ x, dualFactor h x k * factor h x l) = if k=l then h else 0 := by
  have z := changeCell hh k (fun t => testCell t * phi (|t-((l-k:ℤ):ℝ)|/2))
  rw [test_shape] at z
  conv_lhs =>
    enter [2, x]
    rw [dualFactor, factor_eq hh, show x/h-(l:ℝ) = x/h-(k:ℝ)-((l-k:ℤ):ℝ) by push_cast; ring]
  simp only [z,sub_eq_zero]
  by_cases e : l=k
  · simp [e]
  simp [e,Ne.symm e]

theorem pair_dual {h : ℝ} (hh : 0 < h) (k l : ℤ) :
    (∫ x, dualFactor h x k * dualFactor h x l) = if k=l then 576*h else 0 := by
  have z := changeCell hh k (fun t => testCell t * testCell (t-((l-k:ℤ):ℝ)))
  rw [test_self] at z
  conv_lhs =>
    enter [2, x, 2]
    rw [dualFactor, show x/h-(l:ℝ) = x/h-(k:ℝ)-((l-k:ℤ):ℝ) by push_cast; ring]
  unfold dualFactor
  simp only [z,sub_eq_zero]
  by_cases e : l=k
  · simp [e,mul_comm]
  simp [e,Ne.symm e]

end NonLocalLib.Application.S12.Interpolation
