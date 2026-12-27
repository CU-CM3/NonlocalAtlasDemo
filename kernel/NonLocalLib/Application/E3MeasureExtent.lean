module

public import NonLocalLib.Application.E3MeasureScheme
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Compare the descent functional with the original data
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

omit [Nontrivial E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}

open E3.Excess E3Signed E3Transfer
open scoped ContDiff
variable {ν : Measure E} {Φ : ℝ → ℝ}
variable {J₂ P₂ T₂ γ₀ A₀ D₀ X₀ O₀ δ₁ τ₀ b₂ J₃ K₁ : ℝ}

omit [BorelSpace E] in
theorem Scheme.near (d : Scheme μ p σ L) (hu : Profile μ p σ u)
    (hr : 0 < r) (ht : d.l*r ≤ t) (ht' : t ≤ r) (o : E) :
    globalValue μ p σ u o t ≤ d.C*globalValue μ p σ u o r :=
  (d.scales _ _ _ _ hu ((mul_pos d.ratio hr).trans_le ht) ht'
    ((le_inv_mul_iff₀ d.ratio).mpr ht)).1

omit [BorelSpace E] in
theorem Scheme.budget_le (d : Scheme μ p σ L) (hu : Profile μ p σ u)
    (ν : Measure E) (o : E) (hr : 0 < r) :
    d.budget ν u o r ≤ d.bound*(globalValue μ p σ u o r + wolff ν p σ o r) := by
  have h := d.near hu hr (show d.l*r ≤ r/4 by nlinarith [d.small]) (by linarith) o
  have hc := d.factor
  have hf := d.positive
  have hw := wolff_nn ν p σ o r
  have hg := global_nn μ p σ u o hr
  unfold budget bound
  linarith only [mul_le_mul_of_nonneg_left h hc.le,
    mul_nonneg (mul_pos hc hf).le hg,hw,mul_nonneg (mul_pos hc hc).le hw]

end NonLocalLib.Application.E3.MeasureData
