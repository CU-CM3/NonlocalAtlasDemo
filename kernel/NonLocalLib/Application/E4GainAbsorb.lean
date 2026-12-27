module

public import NonLocalLib.Application.E4GainBalance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Absorbing the cutoff error without dividing by an increment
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
theorem absorb_error (hβ : 1 ≤ β) (hx : 0 ≤ X) (ht : 0 ≤ t)
    (hV : 0 ≤ V) (hF : 0 ≤ F) (hA : 0 ≤ A)
    (h₀ : F ≤ A*d) (h₁ : V^(β-1)*d ≤ 2*Y) (hy : 0 ≤ Y) :
    -(8*A*V^(β+1)*t^2) ≤ F*Y*X^2 - 2*F*V^β*X*t := by
  have he : V^(β+1) = V^β*V := by
    rcases hV.eq_or_lt with hz|hz
    · rw [← hz,zero_rpow (by linarith : β+1 ≠ 0),mul_zero]
    exact rpow_add_one hz.ne' _
  have he' : V^β = V^(β-1)*V := by
    rcases hV.eq_or_lt with hz|hz
    · rw [← hz,zero_rpow (by linarith : β ≠ 0),mul_zero]
    rw [← rpow_add_one hz.ne',sub_add_cancel]
  rcases le_total (d*X) (4*V*t) with h|h
  · have hb : F*X ≤ A*(4*V*t) := by
      linarith only [mul_le_mul_of_nonneg_right h₀ hx,mul_le_mul_of_nonneg_left h hA]
    have hc := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ V^β*t)
    rw [he]
    linarith only [hc,show 0 ≤ F*Y*X^2 by positivity]
  have hb := mul_le_mul_of_nonneg_left h (rpow_nonneg hV (β-1))
  have hc := mul_le_mul_of_nonneg_right h₁ hx
  have h₂ : 2*V^β*t ≤ Y*X := by rw [he']; linarith only [hb,hc]
  refine le_trans (neg_nonpos.mpr (by positivity)) (sub_nonneg.mpr ?_)
  linarith only [mul_le_mul_of_nonneg_left h₂ (mul_nonneg hF hx)]

def lossTerm (p β a b v w x y : ℝ) :=
  16*(p-1)*size a b^(p-2)*size v w^(β+1)*|x-y|^2

def tiltedPair (p β a b v w x y : ℝ) :=
  (pressure (p-1) a - pressure (p-1) b)*(pressure β v*x^2-pressure β w*y^2)

theorem tilted_lower (hp : 2 ≤ p) (hβ : 1 ≤ β) (he : a-b = v-w)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    -lossTerm p β a b v w x y ≤ tiltedPair p β a b v w x y := by
  have hm : 1 ≤ p-1 := by linarith
  have hf := upper hm a b
  rw [he,show p-1-1 = p-2 by ring] at hf
  have h₀ := absorb_error hβ (size_nn x y) (abs_nonneg (x-y)) (size_nn v w)
    (abs_nonneg _) (mul_nonneg (by linarith) (rpow_nonneg (size_nn _ _) _))
    hf (lower hβ v w) (abs_nonneg _)
  unfold lossTerm
  exact le_trans (le_of_eq (by ring)) (h₀.trans (tilted hβ (aligned hm hβ he) hx hy))

theorem loss_nonneg (hp : 2 ≤ p) (β a b v w x y : ℝ) : 0 ≤ lossTerm p β a b v w x y := by
  have := size_nn a b
  have := size_nn v w
  have : 0 ≤ p-1 := by linarith
  unfold lossTerm
  positivity

theorem uncut (hp : 2 ≤ p) (hβ : 1 ≤ β) (he : a-b = v-w) :
    |v-w|^(p-1+β) ≤ 2^(p-1+β)*tiltedPair p β a b v w 1 1 := by
  have hm : 1 ≤ p-1 := by linarith
  have hf := gap_power hm a b
  rw [he] at hf
  have h := mul_le_mul hf (gap_power hβ v w) (by positivity) (by positivity)
  rw [rpow_add_of_nonneg (abs_nonneg _) (by linarith) (by linarith),
    rpow_add two_pos,tiltedPair,one_pow,mul_one,mul_one,aligned hm hβ he]
  exact h.trans_eq (by ring)

#print axioms uncut
#print axioms tilted_lower

end NonLocalLib.Application.E4.Gain
