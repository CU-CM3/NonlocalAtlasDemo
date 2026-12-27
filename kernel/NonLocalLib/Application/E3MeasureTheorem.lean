module

public import NonLocalLib.Application.E3MeasureUniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Theorem 1.5, continuity criterion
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

-- claim: E3-t1-5@1
/-- Kuusi, Mingione and Sire, v1, Theorem 1.5. The smallness in (1.29)
is only needed on the indicated subset of the open domain. The precise
representative agrees almost everywhere with the solution, is the actual
limit of the ball means at every point of this subset and is continuous there. -/
theorem continuity_criterion (μ ν : Measure E) [μ.IsAddHaarMeasure] [IsFiniteMeasure ν]
    (hs : s ∈ Ioo (0:ℝ) 1) (hp : 2-s/dim E < p) (hL : 1 ≤ L)
    (hΩ : IsOpen Ω) (hi : Ω' ⊆ Ω) (a₀ : Approximation μ ν Ω p (s*p) L u)
    (hw : UniformW ν p (s*p) Ω') :
    value μ u =ᵐ[μ] u ∧
    (∀ o ∈ Ω', Tendsto (ballMean μ u o) (𝓝[>] 0) (𝓝 (value μ u o))) ∧
    ContinuousOn (value μ u) Ω' := by
  obtain ⟨d⟩ := build_scheme μ hs hp hL
  refine ⟨(a₀.profile d.order).almost,?_,?_⟩
  · intro o ho
    obtain ⟨R,hR,hb⟩ := Metric.isOpen_iff.mp hΩ o (hi ho)
    obtain ⟨δ,hδ,hf⟩ := hw 1 one_pos
    have hr := lt_min hR hδ
    exact (d.limit a₀ hr ((ball_subset_ball (min_le_left R δ)).trans hb)
      (hf o ho _ hr (min_le_right _ _)).1).1
  intro o ho
  obtain ⟨R,hR,hb⟩ := Metric.isOpen_iff.mp hΩ o (hi ho)
  exact d.at_point a₀ hb hR hw ho

#print axioms continuity_criterion

end NonLocalLib.Application.E3.MeasureData
