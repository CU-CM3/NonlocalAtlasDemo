module

public import NonLocalLib.Application.E2HarnackBulk
public import NonLocalLib.Application.E2HarnackExterior
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E2 · A test controlling both regions at once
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

def localNeg (μ : Measure E) (p : ℝ) (u : E → ℝ) (o : E) (R : ℝ) :=
  ∫ y in ball o R, burden p u y ∂μ

def negativeMoment (μ : Measure E) (p σ : ℝ) (u : E → ℝ) (o : E) (R : ℝ) :=
  R^(-dim E) * localNeg μ p u o R + R^σ * outer μ p σ (fun x => -u x) o R

omit [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem negative_nn (μ : Measure E) (p σ : ℝ) (u : E → ℝ) (o : E) (hR : 0 < R) :
    0 ≤ negativeMoment μ p σ u o R :=
  add_nonneg (mul_nonneg (by positivity) (integral_nonneg (burden_nn _ _)))
    (mul_nonneg (by positivity) (outer_nn _ _ _ _ _ _))

omit [Nontrivial E] in
theorem both_regions (hp : 1 < p) (ha : 0 ≤ dim E+σ) (hR : 0 < R)
    (hu : Solution μ Ω p (dim E+σ) L K₀ 0 u) (hi : ball o R ⊆ Ω)
    (hg : Integrable (gain p (dim E+σ)) μ) (hc : Ramp o R (R/8) φ)
    (hw : Integrable (weight p u φ) (μ.restrict (ball o R))) :
    let W := ∫ x in ball o R, weight p u φ x ∂μ
    (2:ℝ)^(-(dim E+σ)) * negativeMoment μ p σ u o R * W ≤
      R^σ * (2 * loss (dim E+σ) L 8 * W * outer μ p σ u o R +
        L*debt μ p σ (R/8)*moment μ (ball o R) p 0 u) := by
  obtain ⟨h₁,h₂,he⟩ := hu.divide hp le_rfl (by positivity) hc hi hg
  have hin := inside hp ha (by positivity) hc (hu.inside o R hi) hg
    (zero_le_one.trans hu.contrast) hu.elliptic hw h₁
  have hout := exterior hp ha hR hc hu hw h₂
  let W := ∫ x in ball o R, weight p u φ x ∂μ
  have hn : 0 ≤ W := integral_nonneg (weight_nn p u hc.pos)
  have hpos := mul_nonneg (show 0 ≤ (2:ℝ)^(-(dim E+σ)) by positivity)
    (mul_nonneg hn (outer_nn μ p σ (fun x => -u x) o R))
  have heq : (2*R)^(-(dim E+σ)) * R^σ = (2:ℝ)^(-(dim E+σ))*R^(-dim E) := by
    rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) hR.le,mul_assoc,← rpow_add hR]
    ring_nf
  simp only [Pi.zero_apply,zero_mul,integral_zero,← show weight p u φ =
    multiplier p (above u 0) φ from rfl] at he
  dsimp only [negativeMoment,localNeg,W] at hpos hin hout ⊢
  have hs := rpow_nonneg hR.le σ
  have h₃ := congrArg (fun t : ℝ => t*W*localNeg μ p u o R) heq
  dsimp only [localNeg,W] at h₃
  linarith only [mul_le_mul_of_nonneg_left hin hs,mul_le_mul_of_nonneg_left hout hs,
    mul_nonneg hs hpos,congrArg (fun t : ℝ => R^σ * t) he,
    h₃]

end NonLocalLib.Application.E2.Harnack
