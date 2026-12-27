module

public import NonLocalLib.Application.N16GainOscillation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N16 · Matching the translated multiplier and the cutoff error to dual Sobolev orders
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


theorem symbol_difference (hs : 0 < s) (hl : s < 1) (ha : 0 < σ) (hb : σ < 1/2)
    (x y : X) :
    |P s x - P s y| ≤ 4*rad (x-y)^2 * W s y * W (s-σ) x := by
  have hf (u v : X) (h : ‖v‖ ≤ ‖u‖) :
      |P s u - P s v| ≤ 2*rad (u-v) * (W s u * W (s-σ) u) := by
    rw [← W_add]
    exact (P_delta hs hl h).trans (mul_le_mul_of_nonneg_left (W_mono (by linarith) _)
      (mul_nonneg (by norm_num) (rad_pos _).le))
  rcases le_total ‖y‖ ‖x‖ with h|h
  · refine (hf x y h).trans ?_
    have he := mul_le_mul_of_nonneg_right (W_ratio_pos hs.le hl.le x y)
      (show 0 ≤ 2*rad (x-y)*W (s-σ) x from mul_nonneg
        (mul_nonneg (by norm_num) (rad_pos _).le) (W_pos _ _).le)
    linarith only [he]
  have he := hf y x h
  rw [abs_sub_comm,rad_swap] at he
  refine he.trans ?_
  have hu := W_ratio (show -1 ≤ s-σ by linarith) (show s-σ ≤ 1 by linarith) y x
  rw [rad_swap] at hu
  have hv := mul_le_mul_of_nonneg_right hu (show 0 ≤ 2*rad (x-y)*W s y from mul_nonneg
    (mul_nonneg (by norm_num) (rad_pos _).le) (W_pos _ _).le)
  linarith only [hv]

theorem wave_bound (ha : 0 < σ) (hb : σ < 1/2) (hv : ‖v‖ ≤ 1) (N : ℕ) (x : X) :
    ‖wave (2*σ) N ⟪v,x⟫‖ ≤ cost (2*σ) * W σ x ^ 2 := by
  rw [← W_sq]
  have hp : 0 < 2*σ := by linarith
  have hl : 2*σ < 1 := by linarith
  refine (upper hp hl _ _).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (le_max_of_le_left zero_le_one) ?_ hp.le) (cost_pos hp hl).le)
  exact max_le (rad_one _) ((abs_real_inner_le_norm v x).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hv).trans (rad_norm _)))

end NonLocalLib.Application.N16.Gain
