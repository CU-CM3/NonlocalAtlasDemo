module

public import NonLocalLib.Application.E3LowerStack
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Bounding the Wolff density on one annulus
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
open E4.Bound hiding rad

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

def thickness (N p σ l : ℝ) := (1/l^(N-σ))^((p-1)⁻¹)/l

theorem thick_pos (N p σ : ℝ) (hl : 0 < l) : 0 < thickness N p σ l := by
  unfold thickness
  positivity

theorem annulus_point (hp : 1 < p) (hs : σ < N) (hl : 0 < l) (hr : 0 < r)
    (ht : l*r ≤ t) (hF : 0 ≤ F) (hf : F ≤ M) :
    packet N p σ t F/t ≤ thickness N p σ l * packet N p σ r M/r := by
  have hp' := sub_pos.mpr hp
  have h₀ := rpow_le_rpow (mul_pos hl hr).le ht (sub_nonneg.mpr hs.le)
  have ht' := (mul_pos hl hr).trans_le ht
  have hM := hF.trans hf
  have h₁ : F/t^(N-σ) ≤ (1/l^(N-σ))*(M/r^(N-σ)) := by
    refine (div_le_div₀ hM hf (by positivity) h₀).trans_eq ?_
    rw [mul_rpow hl.le hr.le]
    field_simp
  have h₂ := rpow_le_rpow (by positivity) h₁ (inv_pos.mpr hp').le
  rw [mul_rpow (by positivity) (by positivity)] at h₂
  refine (div_le_div₀ (by positivity) h₂ (by positivity) ht).trans_eq ?_
  unfold thickness packet
  field_simp

end NonLocalLib.Application.E3.Lower
