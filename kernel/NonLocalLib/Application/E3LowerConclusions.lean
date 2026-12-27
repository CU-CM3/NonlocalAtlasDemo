module

public import NonLocalLib.Application.E3LowerWindow
public import NonLocalLib.Application.E3LowerUnite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Finite potential and divergent averages
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.Lower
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

open E4.Bound hiding rad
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


open E3.MeasureData E2.Harnack
variable {A₁ K₂ c₁ d₃ d₄ z₁ θ₀ d₀' : ℝ}

variable {a₀ : Approximation μ ν Ω p σ L u}

theorem Factors.finite [IsFiniteMeasure ν] (h : Factors μ p σ L)
    (ha : Positive a₀) (hσ : σ < dim E)
    (hΩ : IsOpen Ω) (hi : ball o R ⊆ Ω) (hR : 0 < R)
    (hn : ∀ᵐ y ∂μ.restrict (ball o R), 0 ≤ u y)
    (hw : FiniteW ν p σ o (R/8))
    (hm : Tendsto (ballMean μ u o) (𝓝[>] 0) (𝓝 (value μ u o))) :
    wolff ν p σ o (R/8) ≤
      h.constant*value μ u o + h.constant*tailSize μ p σ (minus u) o (R/2) := by
  rw [show R/8=R/2/4 by ring] at hw ⊢
  rw [← mul_add]
  apply h.fee.ratio.integral (half_pos hR) hw
  intro i
  exact ge_of_tendsto ((hm.add_const _).const_mul _) (h.truncated ha hσ hΩ hi hR hn i)

theorem Factors.infinite [IsFiniteMeasure ν] (h : Factors μ p σ L)
    (ha : Positive a₀) (hσ : σ < dim E)
    (hΩ : IsOpen Ω) (hi : ball o R ⊆ Ω) (hR : 0 < R)
    (hn : ∀ᵐ y ∂μ.restrict (ball o R), 0 ≤ u y)
    (hw : ¬ FiniteW ν p σ o (R/8)) :
    Tendsto (ballMean μ u o) (𝓝[>] 0) atTop := by
  rw [show R/8=R/2/4 by ring] at hw
  refine tendsto_atTop.2 ?_
  intro M
  let T := tailSize μ p σ (minus u) o (R/2)
  have hl := h.fee.ratio
  have he := hl.shells h.fee.orders.exp hσ (half_pos hR) ν o
  obtain ⟨i,hi'⟩ := hl.unbounded (R/2) (fun i => (he i).1) hw (h.constant*(M+T))
  filter_upwards [h.truncated ha hσ hΩ hi hR hn i] with t ht
  exact le_of_add_le_add_right (le_of_mul_le_mul_left (hi'.le.trans ht) h.constant_pos :
    M+T ≤ ballMean μ u o t+T)

end NonLocalLib.Application.E3.Lower
