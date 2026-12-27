module

public import NonLocalLib.Application.N16GainWeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N16 · A pointwise bound for the fractional symbol commutator
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Gain
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace ComplexConjugate FourierTransform

variable {s σ r a b c t R A B C : ℝ} {j k m N : ℕ}

open scoped SchwartzMap ContDiff

variable {n : ℕ}
local notation "X" => C9.Space n
variable {x y z v ξ ζ : C9.Space n}


def P (s : ℝ) (x : X) := ‖x‖^(2*s)
theorem P_nn (s : ℝ) (x : X) : 0 ≤ P s x := by unfold P; positivity
theorem P_meas (s : ℝ) : Measurable (P (n := n) s) := by unfold P; fun_prop

theorem P_control (hs : 0 ≤ s) (x : X) : P s x ≤ W s x ^ 2 := by
  rw [← W_sq]
  exact rpow_le_rpow (norm_nonneg _) (rad_norm x) (by positivity)

theorem W_control (s : ℝ) (x : X) : W s x ^ 2 ≤ 1 + P s x := by
  rw [← W_sq,W,rad]
  rcases le_total 1 ‖x‖ with h|h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left zero_le_one
  rw [max_eq_left h,one_rpow]
  exact le_add_of_nonneg_right (P_nn _ _)

theorem power_loss (hl : s < 1)
    (hb : 0 ≤ b) (ha : 0 < a) (h : b ≤ a) :
    a^(2*s) - b^(2*s) ≤ 2*(a-b) * (a^(2*s)/a) := by
  have hf : (b/a)^2 ≤ (b/a)^(2*s) := by
    rcases hb.eq_or_lt with he|he
    · rw [← he,zero_div,zero_pow (by decide : (2:ℕ) ≠ 0)]
      positivity
    rw [← rpow_two]
    exact rpow_le_rpow_of_exponent_ge (div_pos he ha) ((div_le_one ha).mpr h) (by linarith)
  rw [div_rpow hb ha.le] at hf
  have hd : 0 < a^(2*s) := by positivity
  have he := (le_div_iff₀ hd).mp hf
  rw [div_pow] at he
  have hh := mul_nonneg (sq_nonneg (a-b)) hd.le
  field_simp at he ⊢
  apply le_of_mul_le_mul_left _ ha
  linarith only [he,hh]

theorem P_delta (hs : 0 < s) (hl : s < 1) (h : ‖y‖ ≤ ‖x‖) :
    |P s x - P s y| ≤ 2 * rad (x-y) * W (2*s-1) x := by
  have hxy : P s y ≤ P s x := rpow_le_rpow (norm_nonneg y) h (show 0 ≤ 2*s by positivity)
  rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
  by_cases hx : 1 ≤ ‖x‖
  · have hp := one_pos.trans_le hx
    refine (power_loss hl (norm_nonneg y) hp h).trans ?_
    rw [W,show rad x = ‖x‖ from max_eq_right hx,rpow_sub hp,rpow_one]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((norm_sub_norm_le x y).trans (rad_norm _)) (by norm_num)) (by positivity)
  have hf := P_control hs.le x
  rw [W,show rad x = 1 from max_eq_left (le_of_not_ge hx),one_rpow] at hf
  rw [W,show rad x = 1 from max_eq_left (le_of_not_ge hx),one_rpow]
  linarith only [hf,P_nn s y,rad_one (x-y)]

end NonLocalLib.Application.N16.Gain
