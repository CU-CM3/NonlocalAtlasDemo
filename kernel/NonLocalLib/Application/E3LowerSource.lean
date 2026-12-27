module

public import NonLocalLib.Application.E3LowerTranslation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Compact averaging against a bounded density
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


open E3.MeasureData E2.Harnack
variable {A₁ K₂ c₁ d₃ d₄ z₁ θ₀ d₀' : ℝ}
def perturb (φ η f : E → ℝ) (z : E × E) :=
  φ z.1 * (difference η z.1 z.2 * f z.2)

theorem averaged_rhs (hi : Integrable η μ) (hm : Measurable η)
    (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ C) (hφ : Measurable φ)
    (hρ : Integrable φ μ) (hn : ∀ x, 0 ≤ φ x) (he : (∫ x, φ x ∂μ) = 1)
    (hsmall : ∀ h, φ h ≠ 0 → (∫ x, ‖difference η h x‖ ∂μ) ≤ 1) :
    Integrable (perturb φ η f) (μ.prod μ) ∧
      ‖∫ z, perturb φ η f z ∂μ.prod μ‖ ≤ C := by
  have hc : 0 ≤ C := (norm_nonneg _).trans (hb 0)
  have hp : Measurable (perturb φ η f) := by unfold perturb difference;fun_prop
  have hr (h : E) : Integrable (fun z => perturb φ η f (h,z)) μ ∧
      (∫ z, ‖perturb φ η f (h,z)‖ ∂μ) ≤ φ h * C := by
    by_cases h₀ : φ h = 0
    · simp [perturb,h₀]
    have hd : Integrable (difference η h) μ :=
      hi.sub (memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hi).comp_measurePreserving
        (measurePreserving_sub_right μ h)))
    have ht := hd.mul_bdd hf.aestronglyMeasurable (Eventually.of_forall hb)
    refine ⟨ht.const_mul (φ h),?_⟩
    simp only [perturb,norm_mul,Real.norm_eq_abs (φ h),abs_of_nonneg (hn h),integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (hn h)
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ =>
      mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hd.norm.mul_const C)
      (Eventually.of_forall fun x => mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _))).trans ?_
    rw [integral_mul_const]
    exact mul_le_of_le_one_left hc (hsmall h h₀)
  have hl : Integrable (fun h => ∫ z, ‖perturb φ η f (h,z)‖ ∂μ) μ := by
    refine (hρ.mul_const C).mono' (hp.norm.aestronglyMeasurable.integral_prod_right') ?_
    refine Eventually.of_forall fun h => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact (hr h).2
  have h := (integrable_prod_iff hp.aestronglyMeasurable).mpr
    ⟨Eventually.of_forall (fun h => (hr h).1),hl⟩
  refine ⟨h,(norm_integral_le_integral_norm _).trans ?_⟩
  rw [integral_prod _ h.norm]
  apply (integral_mono hl (hρ.mul_const C) (fun h => (hr h).2)).trans
  rw [integral_mul_const,he,one_mul]

end NonLocalLib.Application.E3.Lower
