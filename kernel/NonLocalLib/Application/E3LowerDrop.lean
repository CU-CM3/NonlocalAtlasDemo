module

public import NonLocalLib.Application.E3LowerTally
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Quantitative drop of the first test at separated heights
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

def toll (p β : ℝ) := (2:ℝ)^(p-1)*2/β

theorem toll_pos (p : ℝ) (hb : 0 < β) : 0 < toll p β := by unfold toll; positivity

theorem drop_gap (hb : 0 < β) (hb' : β ≤ 1) (hy : 0 < y) (hxy : 2*y ≤ x) :
    β/2 ≤ x^β*(y^(-β)-x^(-β)) := by
  have hx : 0 < x := by linarith
  have h₀ := rpow_pos_of_pos hx β
  have h₁ := rpow_le_rpow_of_nonpos hy (show y ≤ x by linarith) (neg_nonpos.mpr hb.le)
  have h₂ := inverse_gap hb hb' hx hy
  have h₃ : β*(x/2)*x^(-β) ≤ x*(y^(-β)-x^(-β)) :=
    (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith : x/2 ≤ x-y) hb.le) h₁
      (by positivity) (mul_nonneg hb.le (by linarith))).trans h₂
  rw [mul_comm (β*(x/2)), rpow_neg hx.le] at h₃
  rw [rpow_neg hx.le]
  field_simp at h₃ ⊢
  linarith

theorem drop_cost (hp : 1 < p) (hb : 0 < β) (hb' : β ≤ 1)
    (hy : 0 < y) (hxy : 2*y ≤ x) (hr : 0 < r) (hk : 1 ≤ r^a*k) :
    x^(p-1) ≤ toll p β*x^β*r^a*
      |k*(x-y)^(p-1)*(x^(-β)-y^(-β))| := by
  have hx : 0 < x := by linarith
  have h₀ : 0 ≤ x-y := by linarith
  have h₁ := rpow_le_rpow hx.le (show x ≤ 2*(x-y) by linarith) (sub_nonneg.mpr hp.le)
  rw [mul_rpow two_pos.le h₀] at h₁
  have h₂ := drop_gap hb hb' hy hxy
  have h₃ := toll_pos p hb
  calc
    _ ≤ 2^(p-1)*(x-y)^(p-1) := h₁
    _ ≤ (2^(p-1)*(x-y)^(p-1))*(r^a*k)*(2/β*(x^β*(y^(-β)-x^(-β)))) := by
      have h₄ : 1 ≤ 2/β*(x^β*(y^(-β)-x^(-β))) := by
        field_simp
        linarith
      exact (le_mul_of_one_le_right (by positivity) hk).trans
        (le_mul_of_one_le_right (mul_nonneg (by positivity) (zero_le_one.trans hk)) h₄)
    _ = toll p β*x^β*r^a*(-(k*(x-y)^(p-1)*(x^(-β)-y^(-β)))) := by unfold toll;ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (neg_le_abs _) (by positivity)

end NonLocalLib.Application.E3.Lower
