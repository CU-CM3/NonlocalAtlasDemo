module

public import NonLocalLib.Application.H4FifthDensity
public import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Jacobian of the inverse stable time map
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
variable {β t : ℝ}

namespace Density

def toTime (t β r : ℝ) := (t/r)^β

def toLevel (t β s : ℝ) := t*s^(-1/β)

theorem left (ht : 0 < t) (hβ : 0 < β) {s : ℝ} (hs : 0 < s) :
    toTime t β (toLevel t β s) = s := by
  rw [toTime,toLevel,show (-1:ℝ)/β = -(1/β) by ring,Real.rpow_neg hs.le,
    show t/(t*(s^(1/β))⁻¹) = s^(1/β) by field_simp,
    ← Real.rpow_mul hs.le,one_div,inv_mul_cancel₀ hβ.ne',Real.rpow_one]

theorem right (ht : 0 < t) (hβ : 0 < β) {r : ℝ} (hr : 0 < r) :
    toLevel t β (toTime t β r) = r := by
  rw [toLevel,toTime,← Real.rpow_mul (by positivity),
    show β*(-1/β) = -1 by field_simp,Real.rpow_neg_one]
  field_simp

theorem image (ht : 0 < t) (hβ : 0 < β) : toLevel t β '' Ioi 0 = Ioi 0 := by
  ext r
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact mul_pos ht (Real.rpow_pos_of_pos hs _)
  intro hr
  exact ⟨toTime t β r,Real.rpow_pos_of_pos (div_pos ht hr) _,right ht hβ hr⟩

theorem change (ht : 0 < t) (hβ : 0 < β) (k g : ℝ → ℝ) :
    (∫ r in Ioi 0, k ((t/r)^β) * g r) =
      (t/β) * ∫ s in Ioi 0, k s * g (t*s^(-1/β)) * s^(-1/β-1) := by
  have hd : ∀ s ∈ Ioi (0:ℝ), HasDerivWithinAt (toLevel t β)
      (t*((-1/β) * s^(-1/β-1))) (Ioi 0) s := by
    intro s hs
    exact ((Real.hasDerivAt_rpow_const (p:= -1/β)
      (Or.inl (show 0 < s from hs).ne')).const_mul t).hasDerivWithinAt
  have hi : InjOn (toLevel t β) (Ioi 0) := by
    intro x hx y hy hxy
    simpa only [left ht hβ (show 0 < x from hx),left ht hβ (show 0 < y from hy)]
      using congrArg (toTime t β) hxy
  have he := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hi
    (fun r => k (toTime t β r) * g r)
  rw [image ht hβ] at he
  change (∫ r in Ioi 0, k (toTime t β r) * g r) = _
  rw [he,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro s hs
  have hp : 0 < s := hs
  dsimp only
  rw [left ht hβ hp,smul_eq_mul,abs_of_nonpos (by
    have h₀ : -1 / β ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hβ.le
    exact mul_nonpos_of_nonneg_of_nonpos ht.le (mul_nonpos_of_nonpos_of_nonneg h₀ (by positivity))),
    toLevel]
  ring

#print axioms change

end Density

end NonLocalLib.Application.H4.Fifth
