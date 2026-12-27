module

public import NonLocalLib.Application.E3LowerConclusions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Lower potential estimate and divergence of averages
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

-- claim: E3-t1-3@1
/-- Kuusi, Mingione and Sire, Theorem 1.3 in v1. The approximation data are
as in Definition 2, with nonnegative densities converging weakly inside Ω.
In (1.25) the representative is the limit of spatial averages. In (1.26)
the entire family of averages diverges, without a subsequence restriction. -/
theorem potential_lower (μ : Measure E) [μ.IsAddHaarMeasure] (hs : s ∈ Ioo (0:ℝ) 1)
    (hp : 2-s/dim E < p) (hl : s*p < dim E) (hL : 1 ≤ L) :
    ∃ C > (0:ℝ), ∀ (ν : Measure E) [IsFiniteMeasure ν] (Ω : Set E) (u : E → ℝ)
      (o : E) (R : ℝ) (a₀ : Approximation μ ν Ω p (s*p) L u),
      Positive a₀ → IsOpen Ω → 0 < R → ball o R ⊆ Ω →
      (∀ᵐ y ∂μ.restrict (ball o R), 0 ≤ u y) →
      (FiniteW ν p (s*p) o (R/8) →
        Tendsto (ballMean μ u o) (𝓝[>] 0) (𝓝 (value μ u o)) ∧
        wolff ν p (s*p) o (R/8) ≤ C*value μ u o + C*tailSize μ p (s*p) (minus u) o (R/2)) ∧
      (¬ FiniteW ν p (s*p) o (R/8) → Tendsto (ballMean μ u o) (𝓝[>] 0) atTop) := by
  obtain ⟨d⟩ := build_scheme μ hs hp hL
  have hp₀ := d.order.exp
  have hs' : s*p < p := mul_lt_of_lt_one_left (zero_lt_one.trans hp₀) hs.2
  obtain ⟨h⟩ := factors μ hp₀ d.order.pos hs' hl hL
  refine ⟨h.constant,h.constant_pos,?_⟩
  intro ν hν Ω u o R a₀ ha hΩ hR hi hn
  refine ⟨?_,h.infinite ha hl hΩ hi hR hn⟩
  intro hw
  have ht := (d.limit a₀ (by positivity : 0 < R/8)
    ((ball_subset_ball (by linarith : R/8 ≤ R)).trans hi) hw).1
  exact ⟨ht,h.finite ha hl hΩ hi hR hn hw ht⟩

#print axioms potential_lower

end NonLocalLib.Application.E3.Lower
