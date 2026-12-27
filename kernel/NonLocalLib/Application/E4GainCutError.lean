module

public import NonLocalLib.Application.E4GainMixed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Absorbing the extra power into the normalization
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
variable {g : ℝ}

def cost (p g : ℝ) := 32*(p-1)/g^2

theorem cost_nn (hp : 2 ≤ p) (g : ℝ) : 0 ≤ cost p g :=
  div_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)

theorem scaled_loss (hp : 2 ≤ p) (hβ : 0 < β) (he : p-2+β = q)
    (hH : 0 < H) (hZ : 0 < Z) (_hg : 0 < g)
    (hv : |v| ≤ 2) (hw : |w| ≤ 2) (ht : |x-y| ≤ t/g) (a b : ℝ) :
    lossTerm p β a b v w x y ≤ cost p g * H^β * (Z^(p-2)*t^2)*
      (((|a| / Z)^q+(|b| / Z)^q)+((|v| / H)^q+(|w| / H)^q)) := by
  have h₀ : size v w ≤ 2 := max_le hv hw
  have h₁ := size_nn v w
  have h₂ := size_nn a b
  have ht' : 0 ≤ t/g := (abs_nonneg _).trans ht
  have h₃ := mul_le_mul (mixed hp hβ he hH hZ a b v w)
    (mul_le_mul h₀ (pow_le_pow_left₀ (abs_nonneg _) ht 2)
      (sq_nonneg _) (by norm_num)) (mul_nonneg h₁ (sq_nonneg _)) (by positivity)
  have hp' : 0 ≤ p-1 := by linarith
  have h₄ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 16*(p-1) by positivity)
  unfold cost lossTerm
  rw [rpow_add' h₁ (by positivity : β+1 ≠ 0),rpow_one]
  refine le_trans (le_of_eq ?_) (h₄.trans_eq ?_)
  · ring
  · ring

theorem cut_gap (hg : 0 < g) (hg' : g ≤ 1) (hc : |x-y| ≤ min (r/g) 1) :
    |x-y| ≤ min r 1/g := by
  rw [le_div_iff₀ hg]
  exact le_min ((le_div_iff₀ hg).mp (hc.trans (min_le_left _ _)))
    ((mul_le_of_le_one_left hg.le (hc.trans (min_le_right _ _))).trans hg')

end NonLocalLib.Application.E4.Gain
