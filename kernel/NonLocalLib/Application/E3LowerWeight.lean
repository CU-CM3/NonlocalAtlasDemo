module

public import NonLocalLib.Application.E3LowerRatio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Lipschitz decreasing weight on nonnegative levels
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.Lower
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

open NonLocalLib.Kernel.ImplicitFlow
variable {x y v w u a₀ a₁ b₀ b₁ z₀ j₀ r₁ r₂ r₀ H₀ H₁ : ℝ}

variable {g : ℝ}

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}

open E3.Excess E3Signed E3Transfer
open scoped ContDiff
variable {J₂ P₂ T₂ γ₀ A₀ D₀ X₀ O₀ δ₁ τ₀ b₂ J₃ K₁ : ℝ}


open E3.MeasureData E2.Harnack
variable {A₁ K₂ c₁ d₃ d₄ z₁ θ₀ d₀' : ℝ}

def level (x : ℝ) := 1 + max x 0
def mask (β c x : ℝ) := c + level x ^ (-β)

theorem level_one (x : ℝ) : 1 ≤ level x := le_add_of_nonneg_right (le_max_right ..)

theorem level_pos (x : ℝ) : 0 < level x := zero_lt_one.trans_le (level_one x)

theorem level_eq (h : 0 ≤ x) : level x = 1+x := by rw [level,max_eq_left h]

theorem mask_bounds (hb : 0 < β) (_hc : 0 ≤ c) (hc' : c ≤ 1) (x : ℝ) :
    c ≤ mask β c x ∧ mask β c x ≤ 2 := by
  exact ⟨le_add_of_nonneg_right (rpow_nonneg (level_pos x).le _),
    dual_small hb (level_one x) hc'⟩

theorem mask_order (hb : 0 < β) (h : y ≤ x) (c : ℝ) :
    mask β c x ≤ mask β c y := by
  have hxy : level y ≤ level x := by unfold level; gcongr
  exact add_le_add_right (rpow_le_rpow_of_nonpos (level_pos y) hxy (by linarith)) c

theorem mask_bound (hb : 0 < β) (hb' : β ≤ 1) (h : y ≤ x) (c : ℝ) :
    mask β c y - mask β c x ≤ x - y := by
  have hx := level_pos x
  have hy := level_pos y
  have hxy : level y ≤ level x := by unfold level; gcongr
  have hl : level x - level y ≤ x-y := by
    unfold level
    rcases le_total x 0 with e | e
    · rw [max_eq_right e, max_eq_right (h.trans e)]
      linarith
    rw [max_eq_left e]
    linarith [le_max_left y 0]
  have e := rpow_one_add_le_one_add_mul_self
    (show -1 ≤ level x/level y-1 by linarith [show 0 ≤ level x/level y by positivity])
    hb.le hb'
  rw [show 1 + (level x/level y-1) = level x/level y by ring, div_rpow hx.le hy.le] at e
  calc
    _ = (level x^β/level y^β - 1) * (level x)^(-β) := by
      rw [mask, mask, rpow_neg hy.le, rpow_neg hx.le]
      field_simp
      ring
    _ ≤ (level x/level y-1)*1 := by
      apply mul_le_mul _ (rpow_le_one_of_one_le_of_nonpos (level_one x) (by linarith))
        (by positivity) (sub_nonneg.mpr ((one_le_div hy).mpr hxy))
      linarith [mul_le_of_le_one_left (sub_nonneg.mpr ((one_le_div hy).mpr hxy)) hb']
    _ = (level x - level y)/level y := by field_simp
    _ ≤ _ := (div_le_self (sub_nonneg.mpr hxy) (level_one y)).trans hl

theorem mask_lip (hb : 0 < β) (hb' : β ≤ 1) (x y c : ℝ) :
    |mask β c x - mask β c y| ≤ |x-y| := by
  rcases le_total x y with e | e
  · rw [abs_of_nonneg (sub_nonneg.mpr (mask_order hb e c)), abs_of_nonpos (sub_nonpos.mpr e),
      neg_sub]
    exact mask_bound hb hb' e c
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (mask_order hb e c)),
    abs_of_nonneg (sub_nonneg.mpr e)]
  exact mask_bound hb hb' e c

end NonLocalLib.Application.E3.Lower
