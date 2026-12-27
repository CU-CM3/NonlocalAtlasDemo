module

public import NonLocalLib.Application.E3LowerFrozen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Inside and exterior contributions with a signed source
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

open E1.Osc E3.Excess
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}

open E2.Harnack
omit [Nontrivial E] in
theorem sub_exterior (hp : 1 < p) (ha : 0 ≤ dim E+σ) (hR : 0 < R)
    (hc : Ramp o R (R/8) φ) (hu : Solution μ Ω p (dim E+σ) L K₀ f u)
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

omit [Nontrivial E] in
theorem sub_regions (hp : 1 < p) (ha : 0 ≤ dim E+σ) (hR : 0 < R)
    (hu : Solution μ Ω p (dim E+σ) L K₀ f u) (hf : ∀ x, f x ≤ 0) (hi : ball o R ⊆ Ω)
    (hg : Integrable (gain p (dim E+σ)) μ) (hc : Ramp o R (R/8) φ)
    (hw : Integrable (weight p u φ) (μ.restrict (ball o R))) :
    let W := ∫ x in ball o R, weight p u φ x ∂μ
    (2:ℝ)^(-(dim E+σ)) * negativeMoment μ p σ u o R * W ≤
      R^σ * (2 * loss (dim E+σ) L 8 * W * outer μ p σ u o R +
        L*debt μ p σ (R/8)*moment μ (ball o R) p 0 u) := by
  obtain ⟨h₁,h₂,he⟩ := hu.divide hp le_rfl (by positivity) hc hi hg
  have hin := inside hp ha (by positivity) hc (hu.inside o R hi) hg
    (zero_le_one.trans hu.contrast) hu.elliptic hw h₁
  have hout := sub_exterior hp ha hR hc hu hw h₂
  let W := ∫ x in ball o R, weight p u φ x ∂μ
  have hn : 0 ≤ W := integral_nonneg (weight_nn p u hc.pos)
  have hpos := mul_nonneg (show 0 ≤ (2:ℝ)^(-(dim E+σ)) by positivity)
    (mul_nonneg hn (outer_nn μ p σ (fun x => -u x) o R))
  have heq : (2*R)^(-(dim E+σ)) * R^σ = (2:ℝ)^(-(dim E+σ))*R^(-dim E) := by
    rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) hR.le,mul_assoc,← rpow_add hR]
    ring_nf
  have h₀ := he.trans_le (integral_nonpos fun x =>
    mul_nonpos_of_nonpos_of_nonneg (hf x) (weight_nn p u hc.pos x))
  simp only [← show weight p u φ = multiplier p (above u 0) φ from rfl] at h₀
  dsimp only [negativeMoment,localNeg,W] at hpos hin hout ⊢
  have hs := rpow_nonneg hR.le σ
  have h₃ := congrArg (fun t : ℝ => t*W*localNeg μ p u o R) heq
  dsimp only [localNeg,W] at h₃
  linarith only [mul_le_mul_of_nonneg_left hin hs,mul_le_mul_of_nonneg_left hout hs,
    mul_nonneg hs hpos,mul_le_mul_of_nonneg_left h₀ hs,
    h₃]

end NonLocalLib.Application.E3.Lower
