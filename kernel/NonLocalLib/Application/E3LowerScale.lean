module

public import NonLocalLib.Application.E3LowerPairing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Simultaneous scaling of both sides of the weak identity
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
open scoped Pointwise

def Forced (μ : Measure E) (Ω : Set E) (K₀ : E → E → ℝ) (p : ℝ)
    (u f : E → ℝ) : Prop :=
  ∀ ζ, ContDiff ℝ ∞ ζ → HasCompactSupport ζ → tsupport ζ ⊆ Ω →
    (∫ z, form K₀ p u ζ z ∂μ.prod μ) = ∫ x, f x * ζ x ∂μ

theorem source_scale (hp : 1 < p) (hu : Space μ p a u) (hη : Space μ p a η)
    (hi : Integrable η μ) (hk : Upper μ a L K₀)
    (hw : Forced μ Ω K₀ p u ψ) (hψ : Measurable ψ) (hC : ∀ x, ‖ψ x‖ ≤ C) (hN : 0 < N)
    (hc : HasCompactSupport φ) (hr : ContDiff ℝ ∞ φ) (hφ : Integrable φ μ)
    (hn : ∀ x, 0 ≤ φ x) (he : (∫ x, φ x ∂μ) = 1)
    (hsm : ∀ h, φ h ≠ 0 → Integrable (E12Energy.density p a (difference (fun x => N*η x) h)) (μ.prod μ) ∧
      (∫ z, E12Energy.density p a (difference (fun x => N*η x) h) z ∂μ.prod μ) ≤ 1)
    (hf : HasCompactSupport η) (hs : tsupport φ + tsupport η ⊆ Ω)
    (ht : ∀ h, φ h ≠ 0 → (∫ x, ‖difference (fun x => N*η x) h x‖ ∂μ) ≤ 1) :
    N * |(∫ z, form K₀ p u η z ∂μ.prod μ) - (∫ x, ψ x * η x ∂μ)| ≤ budget μ L p a u + C := by
  let f := fun x => N * η x
  have hf' : HasCompactSupport f := hf.comp_left (g := fun x => N*x) (mul_zero _)
  have hsf : tsupport f ⊆ tsupport η := tsupport_comp_subset (g := fun x => N*x) (mul_zero _) η
  have hif : Integrable f μ := hi.const_mul N
  obtain ⟨hζ,hζ',hζ''⟩ := smooth_support hc hf' hif hr
    ((Set.add_subset_add (Set.Subset.refl _) hsf).trans hs)
  have h0 := hw _ hζ hζ' hζ''
  have hm : Measurable f := measurable_const.mul hη.measurable
  obtain ⟨ha,hb⟩ := E3Transfer.average_bound hp hu hk hm hr.continuous.measurable hφ hn he hsm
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
  have h₀ := source_diff hif hm hψ hC hc hr.continuous hφ hn he ht
  have h₁ : (fun x => ψ x * f x) = (fun x => N * (ψ x * η x)) := by funext x;unfold f;ring
  rw [h₁,integral_const_mul,← h0] at h₀
  rw [← abs_of_pos hN,← abs_mul,mul_sub]
  exact (abs_sub_le _ _ _).trans (add_le_add hb ((abs_sub_comm _ _).le.trans h₀))

end NonLocalLib.Application.E3.Lower
