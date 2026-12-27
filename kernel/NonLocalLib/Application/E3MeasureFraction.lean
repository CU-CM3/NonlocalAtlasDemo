module

public import NonLocalLib.Application.E3MeasureDissipation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · A positive proportion of admissible partners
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

omit [Nontrivial E]

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}

open E3.Excess E3Signed E3Transfer
open scoped ContDiff
variable {ν : Measure E} {Φ : ℝ → ℝ}
variable {J₂ P₂ T₂ γ₀ A₀ D₀ X₀ O₀ δ₁ τ₀ b₂ J₃ K₁ : ℝ}

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [BorelSpace E] [NormedSpace ℝ E]
    [NormedAddCommGroup E] in
theorem fraction (hS : μ S ≠ ⊤) (hZ : 0 ≤ Z) (hf : IntegrableOn f S μ)
    (hg : IntegrableOn η S μ) (ha : (∫ y in S, f y ∂μ) ≤ μ.real S / 2)
    (hb : (∫ y in S, η y ∂μ) ≤ μ.real S / 4)
    (hF : ∀ y, 0 ≤ f y) (hG : ∀ y, 0 ≤ η y)
    (hj : Integrable J μ) (hn : ∀ y, 0 ≤ J y)
    (h : ∀ᵐ y ∂μ.restrict S, f y < 1 → η y < 1 → Z ≤ J y) :
    μ.real S * Z / 4 ≤ ∫ y, J y ∂μ := by
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hS
  have h₀ : (∫ _ in S, Z ∂μ) ≤ ∫ y in S, J y + Z * (f y + η y) ∂μ := by
    refine integral_mono_ae (integrable_const _) (hj.restrict.add
      ((hf.integrable.add hg.integrable).const_mul _)) ?_
    filter_upwards [h] with y hy
    change Z ≤ J y + Z * (f y + η y)
    by_cases hx : f y < 1 ∧ η y < 1
    · exact (hy hx.1 hx.2).trans (le_add_of_nonneg_right (mul_nonneg hZ (add_nonneg (hF y) (hG y))))
    have h₁ : 1 ≤ f y + η y := by
      by_contra! h'
      exact hx ⟨by linarith [hG y],by linarith [hF y]⟩
    exact le_add_of_nonneg_of_le (hn y) (le_mul_of_one_le_right hZ h₁)
  rw [setIntegral_const,smul_eq_mul,integral_add hj.restrict
    (show Integrable (fun y => Z*(f y+η y)) (μ.restrict S) from
      (hf.integrable.add hg.integrable).const_mul _),integral_const_mul,
    integral_add hf.integrable hg.integrable] at h₀
  refine le_trans ?_ (setIntegral_le_integral hj (Eventually.of_forall hn) (s:=S))
  linarith only [h₀,mul_le_mul_of_nonneg_left (add_le_add ha hb) hZ]

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [BorelSpace E] [NormedSpace ℝ E]
    [NormedAddCommGroup E] in
theorem scaled_row (hf : IntegrableOn f B μ) (hS : S ⊆ B)
    (ha : (∫ y in B, |f y| ∂μ) ≤ C) (ht : 0 < t) (hi : C ≤ D * t) :
    IntegrableOn (fun y => |f y|/t) S μ ∧
    (∫ y in S, |f y|/t ∂μ) ≤ D := by
  refine ⟨(hf.mono_set hS).integrable.abs.div_const _,?_⟩
  rw [integral_div,div_le_iff₀ ht]
  exact (setIntegral_mono_set hf.integrable.abs (Eventually.of_forall fun _ => abs_nonneg _)
    (Eventually.of_forall fun _ => @hS _)).trans (ha.trans hi)

end NonLocalLib.Application.E3.MeasureData
