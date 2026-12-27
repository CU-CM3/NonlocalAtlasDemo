module

public import NonLocalLib.Application.E4GainSecants
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Two-sided signed power estimates
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Gain
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A B C D Y d m Z N q : ℝ}
variable {i j : ℕ}

variable {c τ ρ U G W P X h z : ℝ}
open E4.Bound

variable {θ α T₀ M₀ : ℝ}

open NonLocalLib.Kernel E12Energy E1InteriorSupport E6Coercivity
open Caccioppoli PowerTest E1InteriorCutoff TestSplit E1.Osc

open E3.Excess

open NonLocalLib.Kernel.ImplicitFlow
variable {x y v w u a₀ a₁ b₀ b₁ z₀ j₀ r₁ r₂ r₀ H₀ H₁ : ℝ}
theorem lower (hm : 1 ≤ m) (x y : ℝ) :
    size x y^(m-1)*|x-y| ≤ 2*|pressure m x-pressure m y| := by
  have hs := (pressure_strict (zero_lt_one.trans_le hm)).monotone
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr (hs h))]
    exact lower_ordered hm h
  rw [abs_sub_comm x,abs_sub_comm (pressure m x),size_symm,abs_of_nonneg (sub_nonneg.mpr h),
    abs_of_nonneg (sub_nonneg.mpr (hs h))]
  exact lower_ordered hm h

theorem gap_power (hm : 1 ≤ m) (x y : ℝ) :
    |x-y|^m ≤ 2^m*|pressure m x-pressure m y| := by
  have h₀ := lower hm x y
  have h₁ := rpow_le_rpow (abs_nonneg _) (size_gap x y) (sub_nonneg.mpr hm)
  rw [mul_rpow (by norm_num) (size_nn _ _)] at h₁
  have h₂ := mul_le_mul_of_nonneg_right h₁ (abs_nonneg (x-y))
  have h₃ : |x-y|^m = |x-y|^(m-1)*|x-y| := by
    rcases hm.eq_or_lt with he|he
    · simp [← he]
    exact split_power he (abs_nonneg _)
  rw [h₃]
  rw [mul_assoc] at h₂
  refine h₂.trans ((mul_le_mul_of_nonneg_left h₀ (by positivity)).trans_eq ?_)
  rw [← mul_assoc,← rpow_add_one (by norm_num : (2:ℝ) ≠ 0),sub_add_cancel]

theorem positive_gap (hm : 1 ≤ m) (x y : ℝ) :
    |max x 0^m - max y 0^m| ≤ m * size x y^(m-1) * |x-y| := by
  have hg : |max x 0-max y 0| ≤ |x-y| := by
    rw [abs_le]
    have h₁ := le_abs_self (x-y)
    have h₂ := neg_le_abs (x-y)
    rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy <;>
      simp only [max_eq_left,max_eq_right,hx,hy] <;> constructor <;> linarith
  rcases hm.eq_or_lt with he|he
  · simpa only [← he,one_rpow,rpow_one,sub_self,rpow_zero,one_mul] using hg
  have h₀ := power_gap (M := size x y) he (nonneg x) (nonneg y)
    (max_le ((le_abs_self _).trans (le_max_left _ _)) (size_nn x y))
    (max_le ((le_abs_self _).trans (le_max_right _ _)) (size_nn x y))
  exact h₀.trans (mul_le_mul_of_nonneg_left hg
    (mul_nonneg (zero_le_one.trans hm) (rpow_nonneg (size_nn _ _) _)))

theorem upper (hm : 1 ≤ m) (x y : ℝ) :
    |pressure m x-pressure m y| ≤ 2*m * size x y^(m-1)*|x-y| := by
  have hx := positive_gap hm x y
  have hy := positive_gap hm (-x) (-y)
  simp only [size,abs_neg,neg_sub_neg,abs_sub_comm y x] at hy
  rw [pressure,pressure,abs_le]
  unfold size at hx ⊢
  constructor <;> linarith only [(abs_le.mp hx).1,(abs_le.mp hx).2,(abs_le.mp hy).1,(abs_le.mp hy).2]

end NonLocalLib.Application.E4.Gain
