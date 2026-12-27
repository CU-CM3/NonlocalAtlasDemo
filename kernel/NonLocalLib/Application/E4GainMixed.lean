module

public import NonLocalLib.Application.E4GainAbsorb
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Estimating a mixed term by single-variable moments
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
theorem maxPower (_hq : 0 ≤ q) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    max x y ^ q ≤ x^q + y^q := by
  rcases le_total x y with h|h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (rpow_nonneg hx _)
  rw [max_eq_left h]
  exact le_add_of_nonneg_right (rpow_nonneg hy _)

theorem mixedYoung (ha : 0 ≤ a) (hb : 0 < b) (hq : a+b = q)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : x^a*y^b ≤ x^q+y^q := by
  have hm := hx.trans (le_max_left x y)
  refine (mul_le_mul (rpow_le_rpow hx (le_max_left x y) ha)
    (rpow_le_rpow hy (le_max_right x y) hb.le) (rpow_nonneg hy _)
    (rpow_nonneg hm _)).trans ?_
  rw [← rpow_add' hm (add_pos_of_nonneg_of_pos ha hb).ne',hq]
  exact maxPower (hq ▸ add_nonneg ha hb.le) hx hy

theorem peak_sum (hZ : 0 < Z) (hq : 0 ≤ q) (a b : ℝ) :
    (size a b/Z)^q ≤ (|a| / Z)^q+(|b| / Z)^q := by
  unfold size
  rw [← max_div_div_right hZ.le]
  exact maxPower hq (by positivity) (by positivity)

theorem mixed (hp : 2 ≤ p) (hβ : 0 < β) (he : p-2+β = q) (hH : 0 < H) (hZ : 0 < Z)
    (a b v w : ℝ) :
    size a b^(p-2)*size v w^β ≤ (Z^(p-2)*H^β)*
      (((|a| / Z)^q + (|b| / Z)^q) + ((|v| / H)^q + (|w| / H)^q)) := by
  have hq : 0 ≤ q := by linarith
  have h₁ := div_nonneg (size_nn a b) hZ.le
  have h₂ := div_nonneg (size_nn v w) hH.le
  have h₃ := (mixedYoung (sub_nonneg.mpr hp) hβ he h₁ h₂).trans
    (add_le_add (peak_sum hZ hq a b) (peak_sum hH hq v w))
  apply le_trans _ (mul_le_mul_of_nonneg_left h₃
    (show 0 ≤ Z^(p-2)*H^β by positivity))
  rw [div_rpow (size_nn a b) hZ.le,div_rpow (size_nn v w) hH.le]
  field_simp
  exact le_rfl

end NonLocalLib.Application.E4.Gain
