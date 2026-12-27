module

public import NonLocalLib.Application.E3MeasureLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Theorem 1.4, the global excess integral and mean error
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

-- claim: E3-t1-4@1
/-- Kuusi, Mingione and Sire, v1, (1.28). Volume is μ and the finite measure
ν represents the total variation of the datum. The constant is fixed before
the datum, solution, ball and approximating family. The integral is proved
finite and the value is the limit as the radius tends to zero from above. -/
theorem excess_integral (μ : Measure E) [μ.IsAddHaarMeasure] (hs : s ∈ Ioo (0:ℝ) 1)
    (hp : 2-s/dim E < p) (hL : 1 ≤ L) :
    ∃ C > (0:ℝ), ∀ (ν : Measure E) [IsFiniteMeasure ν] (Ω : Set E) (u : E → ℝ)
      (o : E) (R : ℝ), Approximation μ ν Ω p (s*p) L u → 0 < R → ball o R ⊆ Ω →
      FiniteW ν p (s*p) o R →
      Tendsto (ballMean μ u o) (𝓝[>] 0) (𝓝 (value μ u o)) ∧
      IntegrableOn (fun t => globalValue μ p (s*p) u o t/t) (Ioc 0 R) volume ∧
      (∫ t in Ioc 0 R, globalValue μ p (s*p) u o t/t) + |ballMean μ u o R - value μ u o| ≤
        C*wolff ν p (s*p) o R + C*globalValue μ p (s*p) u o R := by
  obtain ⟨d⟩ := build_scheme μ hs hp hL
  refine ⟨d.priceBound,d.price_pos,?_⟩
  intro ν hν Ω u o R a₀ hR hi h
  obtain ⟨ht,_,hf,hb⟩ := d.limit a₀ hR hi h
  exact ⟨ht,hf,hb.trans_eq (by ring)⟩

#print axioms excess_integral

end NonLocalLib.Application.E3.MeasureData
