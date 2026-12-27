module

public import NonLocalLib.Application.E1Variation
public import NonLocalLib.Application.E2HarnackTheorem
public import NonLocalLib.Application.E1OscThicker
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Lower bounds for signed power differences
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
def size (x y : ℝ) := max |x| |y|

theorem size_nn (x y : ℝ) : 0 ≤ size x y := (abs_nonneg _).trans (le_max_left _ _)
theorem size_symm (x y : ℝ) : size x y = size y x := max_comm _ _

theorem size_gap (x y : ℝ) : |x-y| ≤ 2*size x y := by
  rw [two_mul]
  exact (abs_sub x y).trans (add_le_add (le_max_left _ _) (le_max_right _ _))

theorem pressure_negate (m x : ℝ) : pressure m (-x) = -pressure m x := by
  simp [pressure]

theorem signed_pos (hm : 1 ≤ m) (hx : 0 ≤ x) : pressure m x = x*x^(m-1) := by
  have hm' := zero_lt_one.trans_le hm
  rw [pressure,max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),zero_rpow hm'.ne',sub_zero,
    mul_comm]
  rcases hx.eq_or_lt with h|h
  · rw [← h,zero_rpow hm'.ne',mul_zero]
  rw [← rpow_add_one h.ne',sub_add_cancel]

theorem longer (hm : 1 ≤ m) (hx : 0 ≤ x) (h : |y| ≤ x) :
    x^(m-1)*(x-y) ≤ 2*(pressure m x-pressure m y) := by
  have h₀ := zero_lt_one.trans_le hm
  have h₁ := rpow_nonneg hx (m-1)
  rw [signed_pos hm hx]
  rcases le_total 0 y with hy|hy
  · rw [signed_pos hm hy]
    rw [abs_of_nonneg hy] at h
    have h₂ := rpow_le_rpow hy h (sub_nonneg.mpr hm)
    nlinarith only [mul_le_mul_of_nonneg_left h₂ hy,
      mul_le_mul_of_nonneg_right h h₁]
  have h₂ : pressure m y ≤ 0 := (pressure_strict h₀).monotone hy |>.trans_eq (pressure_zero _)
  nlinarith only [h₂,mul_le_mul_of_nonneg_right (abs_le.mp h).1 h₁]

theorem lower_ordered (hm : 1 ≤ m) (h : y ≤ x) :
    size x y^(m-1)*(x-y) ≤ 2*(pressure m x-pressure m y) := by
  rcases le_total |y| |x| with hy|hx
  · rcases le_or_gt 0 x with h₀|h₀
    · rw [size,max_eq_left hy,abs_of_nonneg h₀]
      rw [abs_of_nonneg h₀] at hy
      exact longer hm h₀ hy
    rw [abs_of_nonpos h₀.le] at hy
    rw [show y = x by linarith [neg_le_abs y]]
    simp
  rcases le_or_gt y 0 with h₀|h₀
  · have h' := longer (x := -y) (y := -x) hm (neg_nonneg.mpr h₀)
      (by rwa [abs_neg,← abs_of_nonpos h₀])
    rw [pressure_negate,pressure_negate] at h'
    rw [size,max_eq_right hx,abs_of_nonpos h₀]
    linarith only [h']
  rw [abs_of_nonneg h₀.le] at hx
  rw [show y = x by linarith [le_abs_self x]]
  simp

end NonLocalLib.Application.E4.Gain
