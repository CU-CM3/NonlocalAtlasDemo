module

public import NonLocalLib.Application.E3MeasureStability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Perturb the homogeneous replacement at two scales
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.MeasureData
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A C D Y d m Z N q : ℝ}
variable {i j : ℕ}

open NonLocalLib.Kernel E12Energy E1InteriorSupport E6Coercivity
open Caccioppoli PowerTest E1InteriorCutoff

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {S T B Ω Ω' : Set E} {u w f v φ η : E → ℝ} {o x y : E}


variable {g L : ℝ} {J : E → ℝ}

open TestSplit

variable {ρ τ : ℝ}

open E4.Bound
variable {c δ₀ lam U T₀ W P X Y₀ G h z : ℝ}
variable {K₀ : E → E → ℝ}

variable [Nontrivial E]

variable {θ α : ℝ}

open E1.Osc
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}

open NonLocalLib.Kernel.ImplicitFlow
variable {ξ z₀ y₀ x₀ : E} {ψ κ : E → ℝ} {b₁ j₀ r₁ r₂ r₀ H₀ H₁ : ℝ}

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}

open E3.Excess E3Signed E3Transfer
open scoped ContDiff
variable {ν : Measure E} {Φ : ℝ → ℝ}
variable {J₂ P₂ T₂ γ₀ A₀ D₀ X₀ O₀ δ₁ τ₀ b₂ J₃ K₁ : ℝ}

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [Nontrivial E] in
theorem reverse_comparison (ho : Orders μ p σ) (hr : 0 < R)
    (hl : 0 < l) (hl' : l ≤ 1/4)
    (hc : Stability μ p σ C) (hC : 0 < C)
    (hk : Scales μ p σ 2 k) (hk' : 0 < k) (hK : Scales μ p σ l⁻¹ K)
    (hu : Profile μ p σ u) (hv : Profile μ p σ v)
    (he : ∀ᵐ y ∂μ, y ∉ ball o (R/2) → v y = u y) :
    globalValue μ p σ u o (l*R) ≤ C*(globalValue μ p σ v o (l*R) +
        K * average μ (expo p) (u-v) o R) ∧
      globalValue μ p σ v o (R/2) ≤
        k*(C*(globalValue μ p σ u o R + average μ (expo p) (u-v) o R)) := by
  have hr' := mul_pos hl hr
  have hs := supported (σ := σ) ho.exp hr he
  rw [← hs]
  have h₀ := (hK _ o R (l*R) (hu.sub hv ho.exp) hr'
    (mul_le_of_le_one_left hr.le (by linarith)) (by rw [inv_mul_cancel_left₀ hl.ne'])).2
  have h₁ := (hk v o R (R/2) hv (half_pos hr) (half_le_self hr.le) (by linarith)).1
  have h₂ := hc _ _ o R hv hu hr
  rw [gauge_sym μ p σ v u] at h₂
  exact ⟨(hc u v o _ hu hv hr').trans
    (mul_le_mul_of_nonneg_left (add_le_add_right h₀ _) hC.le),
    h₁.trans (mul_le_mul_of_nonneg_left h₂ hk'.le)⟩

end NonLocalLib.Application.E3.MeasureData
