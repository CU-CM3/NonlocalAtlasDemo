module

public import NonLocalLib.Application.E3LowerRatio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Upper bound on rising pairs for both weighted tests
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

def charge (p β : ℝ) := 2*p*(2*p/β)^(p-1)

theorem charge_pos (hp : 1 < p) (hb : 0 < β) : 0 < charge p β := by
  have : 0 < p := by linarith
  unfold charge
  positivity

theorem dual_flux (hb : 0 < β) (hb' : β ≤ 1) (hd : Dual β c d) (hy : 1 ≤ y)
    (hxy : y ≤ x) (hp : 1 < p) (ha : 0 ≤ a) (hb₀ : 0 ≤ b)
    (h : (c+y^(-β))*b^p < (c+x^(-β))*a^p) :
    (x-y)^(p-1)*((c+x^(-β))*a^p-(c+y^(-β))*b^p) ≤
      charge p β*x^((1+d)*(p-1))*(a-b)^p := by
  have hy₀ : 0 < y := by linarith
  have hx : 0 < x := hy₀.trans_le hxy
  have hl := dual_order hb (hd.range hb).1 hy₀ hxy hp ha hb₀ h
  have ha' := hb₀.trans_lt hl
  have hp' : 0 < p-1 := by linarith
  have h₀ : 0 < p := by linarith
  have he : 0 < a-b := sub_pos.mpr hl
  have hh : 0 ≤ x-y := by linarith
  have h₁ : (c+x^(-β))*a^p-(c+y^(-β))*b^p ≤ 2*(p*a^(p-1)*(a-b)) := by
    calc
      _ ≤ (c+y^(-β))*(a^p-b^p) := by
        have hh₁ := mul_le_mul_of_nonneg_right (rpow_le_rpow_of_nonpos hy₀ hxy
          (neg_nonpos.mpr hb.le)) (show 0 ≤ a^p by positivity)
        linarith
      _ ≤ _ := mul_le_mul (dual_small hb hy (hd.range hb).2.1) (power_gap hp ha' hb₀)
        (sub_nonneg.mpr (rpow_le_rpow hb₀ hl.le h₀.le)) two_pos.le
  calc
    _ ≤ (x-y)^(p-1)*(2*(p*a^(p-1)*(a-b))) := mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = 2*p*((x-y)*a)^(p-1)*(a-b) := by rw [mul_rpow hh ha]; ring
    _ ≤ 2*p*((2*p/β)*x^(1+d)*(a-b))^(p-1)*(a-b) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (rpow_le_rpow (by positivity) (dual_grad hb hb' hd hy hxy hp ha' hb₀ h)
          hp'.le) (by positivity)) he.le
    _ = _ := by
      rw [mul_rpow (by positivity) he.le, mul_rpow (by positivity) (by positivity),
        ← rpow_mul hx.le, show (a-b)^(p-1) = (a-b)^p/(a-b) by rw [rpow_sub he,rpow_one]]
      unfold charge
      field_simp

end NonLocalLib.Application.E3.Lower
