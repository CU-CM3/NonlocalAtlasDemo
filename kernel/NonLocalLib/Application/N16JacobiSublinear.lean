module

public import NonLocalLib.Application.N16JacobiPair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform estimate for a positive-part power
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Jacobi
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped Real RealInnerProductSpace
open NonLocalLib.Kernel

variable {s t a b c d w p q x y z r R δ ε : ℝ} {i j k m n : ℕ}

theorem subunit (hs : 0 < s) (hl : s < 1) (z : ℝ) :
    |1 - posPow s z| ≤ |1-z| := by
  by_cases hz : z ≤ 0
  · rw [posPow_zero hs hz,sub_zero,abs_of_pos one_pos,abs_of_nonneg (by linarith)]
    linarith
  have hp := lt_of_not_ge hz
  rw [posPow_of_pos _ hp]
  rcases le_total z 1 with h|h
  · have ha := Real.rpow_le_rpow_of_exponent_ge hp h hl.le
    rw [Real.rpow_one] at ha
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_one hp.le h hs.le)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    linarith
  have ha := Real.rpow_le_rpow_of_exponent_le h hl.le
  rw [Real.rpow_one] at ha
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.one_le_rpow h hs.le)),abs_of_nonpos (sub_nonpos.mpr h)]
  linarith

theorem sublinear (hs : 0 < s) (hl : s < 1) (ht : 0 < t) (z : ℝ) :
    |t^s - posPow s z| ≤ t^(s-1)*|t-z| := by
  have hh := mul_le_mul_of_nonneg_left (subunit hs hl (z/t)) (Real.rpow_pos_of_pos ht s).le
  rw [← abs_of_nonneg (Real.rpow_pos_of_pos ht s).le,← abs_mul,← abs_mul,
    mul_sub,mul_one,← posPow_mul s ht.le,mul_div_cancel₀ _ ht.ne'] at hh
  refine hh.trans_eq ?_
  rw [show t^s*(1-z/t) = t^(s-1)*(t-z) by rw [Real.rpow_sub_one ht.ne'];field_simp,
    abs_mul,abs_of_pos (Real.rpow_pos_of_pos ht _)]

theorem decay (hl : s < 1) : Tendsto (fun x : ℝ => x^(s-1)) atTop (𝓝 0) := by
  simpa only [neg_sub] using (tendsto_rpow_neg_atTop (sub_pos.mpr hl))

end NonLocalLib.Application.N16.Jacobi
