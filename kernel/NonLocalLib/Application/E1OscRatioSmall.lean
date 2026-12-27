module

public import NonLocalLib.Application.E1OscMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · Calibration independent of q for the first reduction
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E1.Osc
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

def fits (μ : Measure E) (p σ l L T ε : ℝ) :=
  fee μ p σ L T * ε^(p-1) ≤
    bonus μ p σ * (1/2:ℝ)^(p-1) * l * (1/2:ℝ)^(dim E) * (1/2:ℝ)^p

theorem choose_small (hp : 0 < p) (hc : 0 < C) (ha : 0 < A) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/2 ∧ C*ε^p ≤ A := by
  have ht := div_pos ha hc
  let ε := min ((1:ℝ)/2) ((A/C)^p⁻¹)
  have he : 0 < ε := lt_min (by norm_num) (rpow_pos_of_pos ht _)
  refine ⟨ε,he,min_le_left _ _,(le_div_iff₀' hc).mp ?_⟩
  exact (rpow_le_rpow he.le (min_le_right _ _) hp.le).trans_eq (rpow_inv_rpow ht.le hp.ne')

omit [BorelSpace E] in
theorem calibrated (μ : Measure E) [μ.IsAddHaarMeasure] (hp : 1 < p) (hl : 0 < l)
    (hL : 0 ≤ L) (hT : 0 ≤ T₀) (σ : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/2 ∧ fits μ p σ l L T₀ ε := by
  have hv := bonus_pos μ p σ
  exact choose_small (sub_pos.mpr hp) (fee_pos μ (zero_lt_one.trans hp) σ hL hT)
    (by positivity)

omit [BorelSpace E] in
theorem fits.apply (hc : fits μ p σ l L T₀ ε) (hR : 0 < R) (hH : 0 < H)
    (he : 0 < ε)
    (h₀ : bonus μ p σ * (H/2)^(p-1) * Y ≤
      fee μ p σ L T₀ * R^(dim E) * (ε*H)^p * (ε*H)^(p-1)) :
    Y ≤ l * (R/2)^(dim E) * (ε*H/2)^p := by
  apply (mul_le_mul_iff_right₀ (mul_pos (bonus_pos μ p σ)
    (rpow_pos_of_pos (half_pos hH) (p-1)))).mp
  refine h₀.trans ?_
  have hh := mul_le_mul_of_nonneg_right hc
    (show 0 ≤ R^(dim E) * (ε*H)^p * H^(p-1) by positivity)
  rw [show ε*H/2 = (1:ℝ)/2*(ε*H) by ring,show R/2 = (1:ℝ)/2*R by ring,
    show H/2 = (1:ℝ)/2*H by ring,
    mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) (mul_pos he hH).le,
    mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) hR.le,
    mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) hH.le,mul_rpow (z := p-1) he.le hH.le]
  linarith only [hh]

end NonLocalLib.Application.E1.Osc
