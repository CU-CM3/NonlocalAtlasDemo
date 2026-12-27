module

public import NonLocalLib.Application.E3LowerSource
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Error in the right hand side after smoothing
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
theorem source_diff (hi : Integrable η μ) (hm : Measurable η)
    (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ C)
    (hc : HasCompactSupport φ) (hφ : Continuous φ)
    (hρ : Integrable φ μ) (hn : ∀ x, 0 ≤ φ x) (he : (∫ x, φ x ∂μ) = 1)
    (hsmall : ∀ h, φ h ≠ 0 → (∫ x, ‖difference η h x‖ ∂μ) ≤ 1) :
    |(∫ x, f x * η x ∂μ) - (∫ x, f x * mollify μ φ η x ∂μ)| ≤ C := by
  obtain ⟨ha,ha'⟩ := averaged_rhs hi hm hf hb hφ.measurable hρ hn he hsmall
  have hrow (x : E) : (∫ h, perturb φ η f (h,x) ∂μ) =
      f x * η x - f x * mollify μ φ η x := by
    have hj : Integrable (fun h => φ h * η (x-h)) μ :=
      (hc.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ) hφ
        hi.locallyIntegrable x).integrable
    have hh : (fun h => perturb φ η f (h,x)) =
        fun h => f x * (φ h * η x - φ h * η (x-h)) := by
      funext h;unfold perturb difference;ring
    rw [hh,integral_const_mul,integral_sub (hρ.mul_const _) hj,integral_mul_const,he,one_mul,mul_sub]
    rfl
  have h₁ : Integrable (fun x => f x*η x) μ := by
    simpa only [mul_comm] using hi.mul_bdd hf.aestronglyMeasurable (Eventually.of_forall hb)
  have h₂ : Integrable (fun x => f x * mollify μ φ η x) μ := by
    apply (h₁.sub ha.integral_prod_right).congr
    refine Eventually.of_forall fun x => ?_
    rw [Pi.sub_apply,hrow,sub_sub_cancel]
  rw [integral_prod_symm _ ha] at ha'
  simp_rw [hrow] at ha'
  rwa [integral_sub h₁ h₂,Real.norm_eq_abs] at ha'

end NonLocalLib.Application.E3.Lower
