module

public import NonLocalLib.Application.E2HarnackOutside
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E2 · Integrated exterior term for the cut-off test
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E2.Harnack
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

open E1.Osc E3.Excess
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}

omit [Nontrivial E] in
theorem exterior (hp : 1 < p) (ha : 0 ≤ dim E+σ) (hR : 0 < R)
    (hc : Ramp o R (R/8) φ) (hu : Solution μ Ω p (dim E+σ) L K₀ 0 u)
    (hw : Integrable (weight p u φ) (μ.restrict (ball o R)))
    (hi : Integrable (crossing K₀ (gradient p u) (weight p u φ))
      ((μ.restrict (ball o R)).prod (μ.restrict (ball o R)ᶜ))) :
    let ν := μ.restrict (ball o R)
    let τ := μ.restrict (ball o R)ᶜ
    let w := weight p u φ
    (2:ℝ)^(-(dim E+σ)) * ((∫ x, w x ∂ν)*outer μ p σ (fun x => -u x) o R) ≤
      (∫ z, crossing K₀ (gradient p u) w z ∂ν.prod τ) +
        loss (dim E+σ) L 8 * ((∫ x, w x ∂ν)*outer μ p σ u o R) := by
  let ν := μ.restrict (ball o R)
  let τ := μ.restrict (ball o R)ᶜ
  have hm : ∀ᵐ z : E × E ∂ν.prod τ, z ∈ ball o R ×ˢ (ball o R)ᶜ := by
    unfold ν τ
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_ball.prod measurableSet_ball.compl)
  have hj := side_integrable hp hu.measurable hu.tail o hR
  have hl := side_integrable hp hu.neg.measurable hu.neg.tail o hR
  have h₁ := (hw.mul_prod hl).const_mul ((2:ℝ)^(-(dim E+σ)))
  have h₂ := (hw.mul_prod hj).const_mul (loss (dim E+σ) L 8)
  have h := integral_mono_ae h₁ (hi.add h₂) (by
    filter_upwards [hm,symmetric_pair (ball o R) (ball o R)ᶜ hu.elliptic] with z hz hk
    exact outer_credit hp ha (zero_le_one.trans hu.contrast) hR hz.1 hz.2 hc hk u)
  rw [integral_const_mul,integral_prod_mul,Pi.add_def,integral_add hi h₂,
    integral_const_mul,integral_prod_mul] at h
  exact h

end NonLocalLib.Application.E2.Harnack
