module

public import NonLocalLib.Application.E3LowerFlux
public import NonLocalLib.Application.E3LowerWeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · A separate cost for negative exterior values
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

def rise (p β : ℝ) := 2^(p-1) * (charge p β + 2)

theorem rise_pos (hp : 1 < p) (hb : 0 < β) : 0 < rise p β := by
  have := charge_pos hp hb
  unfold rise
  positivity

theorem split_flux (hb : 0 < β) (hb' : β ≤ 1) (hd : Dual β c d) (hx : 0 ≤ x)
    (hxy : y ≤ x) (hp : 1 < p) (ha : 0 ≤ a) (ha' : a ≤ 1) (hb₀ : 0 ≤ b)
    (h : (mask β c y)*b^p < (mask β c x)*a^p) :
    (x-y)^(p-1)*(mask β c x*a^p-mask β c y*b^p) ≤
      rise p β*(level x^((1+d)*(p-1))*(a-b)^p + clip (-y)^(p-1)) := by
  have hy := level_one y
  have hxy' : level y ≤ level x := by unfold level; gcongr
  have hl := dual_order hb (hd.range hb).1 (level_pos y) hxy' hp ha hb₀ h
  have hp' : 0 < p-1 := by linarith
  have hx' := level_pos x
  have hh : 0 ≤ level x-level y := by linarith
  have hg := nonneg (-y)
  have h₁ := dual_flux hb hb' hd hy hxy' hp ha hb₀ h
  have he : x-y = level x-level y+clip (-y) := by
    rw [level_eq hx,level,clip]
    rcases le_total y 0 with e | e
    · rw [max_eq_right e,max_eq_left (neg_nonneg.mpr e)]
      ring
    rw [max_eq_left e,max_eq_right (neg_nonpos.mpr e)]
    ring
  have h₃ := (hd.range hb).1
  have e := mask_bounds hb h₃ (hd.range hb).2.1
  have h₂ : mask β c x*a^p-mask β c y*b^p ≤ 2 := by
    have h₄ := h₃.trans (e y).1
    have h₅ := rpow_le_one ha ha' (by linarith : 0 ≤ p)
    exact (sub_le_self _ (mul_nonneg h₄ (by positivity))).trans
      ((mul_le_mul (e x).2 h₅ (by positivity) two_pos.le).trans_eq (mul_one _))
  rw [he]
  have h₀ := mul_le_mul_of_nonneg_right (sum_power hp'.le hh hg) (sub_nonneg.mpr h.le)
  refine h₀.trans ?_
  rw [rise, mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change (level x-level y)^(p-1)*(mask β c x*a^p-mask β c y*b^p) ≤ _ at h₁
  have h₆ := mul_le_mul_of_nonneg_left h₂ (rpow_nonneg hg (p-1))
  have h₇ := sub_pos.mpr hl
  have h₈ := charge_pos hp hb
  linarith [show 0 ≤ level x^((1+d)*(p-1))*(a-b)^p by positivity,
    show 0 ≤ charge p β*clip (-y)^(p-1) by positivity]

end NonLocalLib.Application.E3.Lower
