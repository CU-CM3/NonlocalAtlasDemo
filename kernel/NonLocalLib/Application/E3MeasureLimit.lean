module

public import NonLocalLib.Application.E3MeasureApply
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Precise values obtained as the full limit of the averages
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


variable [IsFiniteMeasure ν]
def value (μ : Measure E) (u : E → ℝ) (o : E) :=
  limUnder (𝓝[>] (0:ℝ)) (ballMean μ u o)

def Scheme.priceBound (d : Scheme μ p σ L) :=
  (d.C/d.l+2*d.C)*d.bound

omit [Nontrivial E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [BorelSpace E] in
theorem Scheme.price_pos (d : Scheme μ p σ L) : 0 < d.priceBound :=
  mul_pos (add_pos (div_pos d.factor d.ratio) (mul_pos (by norm_num) d.factor)) d.bound_pos

theorem Scheme.limit (d : Scheme μ p σ L) (a₀ : Approximation μ ν Ω p σ L u)
    (hR : 0 < R) (hi : ball o R ⊆ Ω) (h : FiniteW ν p σ o R) :
    Tendsto (ballMean μ u o) (𝓝[>] 0) (𝓝 (value μ u o)) ∧
    Tendsto (globalValue μ p σ u o) (𝓝[>] 0) (𝓝 0) ∧
    IntegrableOn (integrand (globalValue μ p σ u o)) (Ioc 0 R) volume ∧
    (∫ t in Ioc 0 R, globalValue μ p σ u o t/t) + |ballMean μ u o R - value μ u o| ≤
      d.priceBound*(globalValue μ p σ u o R + wolff ν p σ o R) := by
  have hu := a₀.profile d.order
  have he := d.iterate a₀ hR hi h
  have hn := d.comparable hu o R
  obtain ⟨v,hv,hb⟩ := he.limit (mul_pos (by norm_num) d.factor) (d.nearby_mean hu o R)
  obtain ⟨hf,hf'⟩ := he.integrate d.factor hn (global_measurable μ o p σ hu.measurable)
  rw [value,hv.limUnder_eq]
  refine ⟨hv,he.vanish hn,hf,(add_le_add hf' hb).trans ?_⟩
  rw [← add_mul,priceBound,mul_assoc]
  exact mul_le_mul_of_nonneg_left (d.budget_le hu ν o hR)
    (add_pos (div_pos d.factor d.ratio) (mul_pos (by norm_num) d.factor)).le

#print axioms Scheme.limit

end NonLocalLib.Application.E3.MeasureData
