module

public import NonLocalLib.Application.E3LowerExtend
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Freeze the law at an approximant with the true smooth density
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

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}

open E3.Excess E3Signed E3Transfer
open scoped ContDiff
variable {ν : Measure E} {Φ : ℝ → ℝ}
variable {J₂ P₂ T₂ γ₀ A₀ D₀ X₀ O₀ δ₁ τ₀ b₂ J₃ K₁ : ℝ}


open E3.MeasureData E2.Harnack
variable {A₁ K₂ c₁ d₃ d₄ z₁ θ₀ d₀' : ℝ}
def scaledData (L : ℝ) (f : E → ℝ) (x : E) := L*L*f x

theorem frozen_equation (ho : Orders μ p σ) (hΩ : IsOpen Ω)
    (hg : Law p (dim E+σ) L K₀ Φ) (hu : Space μ p (dim E+σ) u)
    (he : SmoothData μ Ω K₀ Φ u f) (hf : Continuous f) (hc : HasCompactSupport f) :
    Solution μ Ω p (dim E+σ) (contrast L) (frozen p L K₀ Φ u) (scaledData L f) u := by
  have ha := add_pos (dim_pos (E:=E)) ho.pos
  have hk := hg.frame hu.measurable ha μ
  have hm : Measurable (scaledData L f) := measurable_const.mul hf.measurable
  have hw : Forced μ Ω (frozen p L K₀ Φ u) p u (scaledData L f) := by
    intro ζ hd hs ht
    rw [hg.identity ho.exp he hd hs ht]
    simp only [scaledData,mul_assoc (L*L),integral_const_mul]
  have hh : HasCompactSupport (scaledData L f) :=
    hc.comp_left (g := fun x => L*L*x) (mul_zero _)
  obtain ⟨C,hC⟩ := IsCompact.exists_bound_of_continuousOn hh
    (show Continuous (scaledData L f) by unfold scaledData;fun_prop).continuousOn
  have hb (x : E) : ‖scaledData L f x‖ ≤ max C 0 := by
    by_cases hx : x ∈ tsupport (scaledData L f)
    · exact (hC x hx).trans (le_max_left _ _)
    rw [image_eq_zero_of_notMem_tsupport hx,norm_zero]
    exact le_max_right _ _
  refine ⟨hk.one,?_,hm,hu.measurable,
    fun _ _ _ => localize hu _,whole_tail hu ho.exp ha.le ho.integrable,?_⟩
  · filter_upwards [hk.upper.bound] with z hz
    exact ⟨hk.lower _ _,hz⟩
  intro η hη hf' ht _
  exact ⟨test_int ho.exp hu hη hk.upper hu.measurable (fun _ _ => rfl),
    hw.extend hm hb hΩ ho.exp hu hk.upper hη hf' ht⟩

#print axioms frozen_equation

end NonLocalLib.Application.E3.Lower
