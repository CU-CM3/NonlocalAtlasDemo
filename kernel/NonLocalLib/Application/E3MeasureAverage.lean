module

public import NonLocalLib.Application.E3MeasureAdmissible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Extending a smooth dual bound by mollified testing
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

open scoped Pointwise Convolution

def Limited (μ : Measure E) (Ω : Set E) (K₀ : E → E → ℝ) (p : ℝ) (u : E → ℝ) (F : ℝ) :=
  ∀ (ζ : E → ℝ) (N : ℝ), 0 < N → ContDiff ℝ ∞ ζ → HasCompactSupport ζ → tsupport ζ ⊆ Ω →
    (∀ x, |ζ x| ≤ N) → (∫ z, form K₀ p u ζ z ∂μ.prod μ) ≤ N*F

theorem mollified_cap (hi : Integrable η μ) (hc : HasCompactSupport φ)
    (hr : Continuous φ) (hφ : Integrable φ μ) (hn : ∀ x, 0 ≤ φ x)
    (he : (∫ x, φ x ∂μ) = 1) (hb : ∀ x, |η x| ≤ N) (x : E) :
    |mollify μ φ η x| ≤ N := by
  have hj : Integrable (fun h => φ h * η (x-h)) μ :=
    (hc.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ) hr hi.locallyIntegrable x).integrable
  change |∫ h, φ h * η (x-h) ∂μ| ≤ N
  refine abs_integral_le_integral_abs.trans ((integral_mono hj.abs (hφ.mul_const N) ?_).trans_eq ?_)
  · intro y
    dsimp only
    rw [abs_mul,abs_of_nonneg (hn y)]
    exact mul_le_mul_of_nonneg_left (hb _) (hn y)
  rw [integral_mul_const,he,one_mul]

theorem limited_scale (hp : 1 < p) (hu : Space μ p a u) (hη : Space μ p a η)
    (hi : Integrable η μ) (hk : Upper μ a L K₀)
    (hw : Limited μ Ω K₀ p u F) (hN : 0 < N)
    (hc : HasCompactSupport φ) (hr : ContDiff ℝ ∞ φ) (hφ : Integrable φ μ)
    (hn : ∀ x, 0 ≤ φ x) (he : (∫ x, φ x ∂μ) = 1)
    (hsm : ∀ h, φ h ≠ 0 → Integrable (density p a (difference (fun x => N*η x) h)) (μ.prod μ) ∧
      (∫ z, density p a (difference (fun x => N*η x) h) z ∂μ.prod μ) ≤ 1)
    (hf : HasCompactSupport η) (hs : tsupport φ + tsupport η ⊆ Ω)
    (ht : ∀ x, |η x| ≤ 1) :
    N * ((∫ z, form K₀ p u η z ∂μ.prod μ)-F) ≤ budget μ L p a u := by
  let f := fun x => N * η x
  have hf' : HasCompactSupport f := hf.comp_left (g := fun x => N*x) (mul_zero _)
  have hsf : tsupport f ⊆ tsupport η := tsupport_comp_subset (g := fun x => N*x) (mul_zero _) η
  have hif : Integrable f μ := hi.const_mul N
  have hbound (x : E) : |f x| ≤ N := by
    rw [show f x = N * η x from rfl,abs_mul,abs_of_pos hN]
    exact mul_le_of_le_one_right hN.le (ht x)
  obtain ⟨hζ,hζ',hζ''⟩ := smooth_support hc hf' hif hr
    ((Set.add_subset_add (Set.Subset.refl _) hsf).trans hs)
  have h0 := hw _ N hN hζ hζ' hζ'' (mollified_cap hif hc hr.continuous hφ hn he hbound)
  have hm : Measurable f := measurable_const.mul hη.measurable
  obtain ⟨ha,hb⟩ := average_bound hp hu hk hm hr.continuous.measurable hφ hn he hsm
  have hrow := average_row K₀ u p hif hc hr.continuous hφ he
  have hform : form K₀ p u f = fun z => N * form K₀ p u η z := by
    funext z
    unfold form test f
    ring
  have hu' : Integrable (form K₀ p u f) (μ.prod μ) := by
    rw [hform]
    exact (test_int hp hu hη hk hu.measurable (fun _ _ => rfl)).const_mul N
  have hζi : Integrable (form K₀ p u (mollify μ φ f)) (μ.prod μ) := by
    apply (hu'.sub ha.integral_prod_right).congr
    refine Eventually.of_forall fun z => ?_
    rw [Pi.sub_apply,hrow,sub_sub_cancel]
  rw [integral_prod_symm _ ha] at hb
  simp_rw [hrow] at hb
  rw [integral_sub hu' hζi,hform,integral_const_mul,Real.norm_eq_abs] at hb
  linarith only [h0,(le_abs_self _).trans hb]

end NonLocalLib.Application.E3.MeasureData
