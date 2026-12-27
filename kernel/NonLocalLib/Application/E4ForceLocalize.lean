module

public import NonLocalLib.Application.E4ForceCharge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · A uniform signed weak-form localization error
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Force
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
omit [Nontrivial E]

theorem localize (hp : 1 < p) (ha : 0 ≤ dim E+σ) (hR : 0 < R) (hd : 0 < d)
    (hU : 0 ≤ U) (hm : MeasurableSet S) (hS : S ⊆ ball o (R-R/4))
    (hx : ∀ᵐ x ∂μ.restrict (ball o R), |u x| ≤ U) (hz : ∀ x ∉ S, η x = 0)
    (hη : ∀ x, |η x| ≤ d) (hg : Integrable (gain p (dim E+σ)) μ)
    (hr : Remote μ p (dim E+σ) u) (ht : outside μ p σ u o R ≤ Y)
    (hi : Integrable (action p (dim E+σ) u η) (μ.prod μ)) :
    let ν := μ.restrict (ball o R)
    |(∫ z, action p (dim E+σ) u η z ∂μ.prod μ) -
      ∫ z, action p (dim E+σ) u η z ∂ν.prod ν| ≤ d * (charge μ p σ R U Y * μ.real S) := by
  let B := ball o R
  have hB : MeasurableSet B := measurableSet_ball
  have hs : S ⊆ B := hS.trans (ball_subset_ball (by linarith))
  have hn : ∀ᵐ y ∂μ.restrict Bᶜ, η y = 0 := by
    filter_upwards [ae_restrict_mem hB.compl] with y hy
    exact hz y (fun h => hy (hs h))
  have hh (x y : E) : gradient p u y x = -gradient p u x y := PowerTest.swap _ _ _
  obtain ⟨_,hb,hc⟩ := TestSplit.parts (μ := μ.restrict B) (k := kernel (dim E+σ)) hh hn
    (by rw [Measure.restrict_add_restrict_compl hB];exact hi)
  rw [Measure.restrict_add_restrict_compl hB] at hc
  dsimp only
  rw [show action p (dim E+σ) u η = test (kernel (dim E+σ)) (gradient p u) η from rfl,
    hc, add_sub_cancel_left]
  exact crossing_le hp ha hR hd hU hm hS hx hz hη hg hr ht hb

theorem transfer (hp : 1 < p) (ha : 0 ≤ dim E+σ) (hR : 0 < R) (hd : 0 < d)
    (hU : 0 ≤ U) (hm : MeasurableSet S) (hS : S ⊆ ball o (R-R/4))
    (hx : ∀ᵐ x ∂μ.restrict (ball o R), |u x| ≤ U) (hz : ∀ x ∉ S, η x = 0)
    (hη : ∀ x, |η x| ≤ d) (hg : Integrable (gain p (dim E+σ)) μ)
    (hr : Remote μ p (dim E+σ) u) (ht : outside μ p σ u o R ≤ Y)
    (hi : Integrable (action p (dim E+σ) u η) (μ.prod μ))
    (hw : Space μ p (dim E+σ) w) (he : EqOn w u (ball o R)) (hle : ∀ y, |w y| ≤ |u y|)
    (hs : Space μ p (dim E+σ) η) :
    (∫ z, action p (dim E+σ) w η z ∂μ.prod μ) ≤
      (∫ z, action p (dim E+σ) u η z ∂μ.prod μ) + 2*d*(charge μ p σ R U Y * μ.real S) := by
  have hw' := whole_tail hw hp ha hg
  have ht' : outside μ p σ w o R ≤ Y := by
    refine (integral_mono (hw' o R hR) (hr o R hR) fun y => ?_).trans ht
    exact mul_le_mul_of_nonneg_left
      (rpow_le_rpow (abs_nonneg _) (hle y) (sub_nonneg.mpr hp.le)) (rad_nn _ _)
  have hx' : ∀ᵐ x ∂μ.restrict (ball o R), |w x| ≤ U :=
    hx.mono (fun y hy => (hle y).trans hy)
  let ν := μ.restrict (ball o R)
  have heq : (∫ z, action p (dim E+σ) w η z ∂ν.prod ν) =
      ∫ z, action p (dim E+σ) u η z ∂ν.prod ν := by
    apply integral_congr_ae
    unfold ν
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_ball.prod measurableSet_ball)] with z hz'
    simp only [action,test,gradient,he hz'.1,he hz'.2]
  have h := localize hp ha hR hd hU hm hS hx hz hη hg hr ht hi
  have h' := localize hp ha hR hd hU hm hS hx' hz hη hg hw' ht' (action_integrable hp hw hs)
  dsimp only at h h'
  rw [heq] at h'
  linarith only [(abs_le.mp h).1,(abs_le.mp h').2]

end NonLocalLib.Application.E4.Force
