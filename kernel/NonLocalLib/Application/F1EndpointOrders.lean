module

public import NonLocalLib.Kernel.Oscillation
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The parameter range printed in the cube embedding
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F1.Endpoint
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {d : ℕ} {p s q θ r a b c x y z t : ℝ} {k n : ℕ}

/-- Parameters of (8), with the more restrictive printed hypothesis sp < 1. -/
structure Orders (d : ℕ) (s p : ℝ) : Prop where
  dim : 1 ≤ d
  low : 1/2 ≤ s
  high : s < 1
  one : 1 ≤ p
  limit : s*p < 1

def weight (d : ℕ) (s p : ℝ) := (d:ℝ) + s*p

def ratio (d : ℕ) (s p : ℝ) := ((d:ℝ)-s*p)/d

def critical (d : ℕ) (s p : ℝ) := p / ratio d s p

namespace Orders
variable (h : Orders d s p)
include h

theorem dim' : (1:ℝ) ≤ d := by exact_mod_cast h.dim
theorem dim_pos : (0:ℝ) < d := zero_lt_one.trans_le h.dim'
theorem pos : 0 < p := zero_lt_one.trans_le h.one
theorem less : p ≤ 2 := by nlinarith [h.limit,h.low,h.pos]
theorem spos : 0 < s := by linarith [h.low]
theorem drop : 0 < 1-s := sub_pos.mpr h.high
theorem sub : 0 < (d:ℝ)-s*p := sub_pos.mpr (h.limit.trans_le h.dim')
theorem gap : 0 < ratio d s p := div_pos h.sub h.dim_pos
theorem small : ratio d s p ≤ 1 := (div_le_one h.dim_pos).mpr
  (sub_le_self _ (mul_pos h.spos h.pos).le)
theorem range : 1 ≤ weight d s p :=
  h.dim'.trans (le_add_of_nonneg_right (mul_pos h.spos h.pos).le)
theorem scale : weight d s p ≤ (d:ℝ)+1 := add_le_add le_rfl h.limit.le
theorem large : p ≤ critical d s p :=
  (le_div_iff₀ h.gap).mpr (mul_le_of_le_one_right h.pos.le h.small)
theorem qone : 1 ≤ critical d s p := h.one.trans h.large
theorem qpos : 0 < critical d s p := h.pos.trans_le h.large
theorem quotient : (critical d s p)⁻¹ = p⁻¹ - s/(d:ℝ) := by
  have hp := h.pos
  have hd := h.dim_pos
  unfold critical ratio
  rw [inv_div]
  field_simp

theorem half_factor : 2 ≤ (2:ℝ)^weight d s p :=
  (Real.rpow_one 2).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) h.range)

theorem dilation : (2:ℝ)^(p*(1-s)) - 1 ≤ 8*(1-s) := by
  have hd := h.drop
  have ha := (mul_pos h.pos hd).le
  have hb : p*(1-s) ≤ 2 := by nlinarith [h.less,h.pos,h.spos]
  have k := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hb
  rw [Real.rpow_two] at k
  have ht := Real.add_one_le_exp (-(log 2*(p*(1-s))))
  rw [Real.exp_neg,← Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)] at ht
  have e : 0 < (2:ℝ)^(p*(1-s)) := by positivity
  have l := (le_div_iff₀ e).mp (by rw [one_div];exact ht :
    -(log 2*(p*(1-s))) + 1 ≤ 1 / (2:ℝ)^(p*(1-s)))
  have m : log 2 * (p*(1-s)) ≤ 2*(1-s) := by
    have f := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    linarith [mul_le_mul_of_nonneg_right f ha, mul_le_mul_of_nonneg_right h.less hd.le]
  linarith [mul_le_mul m k e.le (by positivity)]
end Orders

end NonLocalLib.Application.F1.Endpoint
