module

public import NonLocalLib.Application.E4BoundIterate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Selecting the starting height from the full Lp mean
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Bound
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

def average (μ : Measure E) (p : ℝ) (u : E → ℝ) (o : E) (R : ℝ) :=
  ((∫ x in ball o R, |u x|^p ∂μ)/μ.real (ball o R))^p⁻¹

omit [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem avg_nn (μ : Measure E) (p : ℝ) (u : E → ℝ) (o : E) (R : ℝ) :
    0 ≤ average μ p u o R :=
  rpow_nonneg (div_nonneg (integral_nonneg (pth_nn _ _)) ENNReal.toReal_nonneg) _

theorem avg_pow [Nontrivial E] (hp : 0 < p) (hR : 0 < R) (μ : Measure E)
    [μ.IsAddHaarMeasure] (u : E → ℝ) (o : E) :
    average μ p u o R ^ p = (∫ x in ball o R, |u x|^p ∂μ)/(unitVol μ * R^(dim E)) := by
  have h₀ : 0 ≤ (∫ x in ball o R, |u x|^p ∂μ)/μ.real (ball o R) :=
    div_nonneg (integral_nonneg (pth_nn _ _)) ENNReal.toReal_nonneg
  rw [average,rpow_inv_rpow h₀ hp.ne',← Measure.addHaar_real_closedBall_eq_addHaar_real_ball μ o R,
    Measure.addHaar_real_closedBall μ o hR.le,dim,rpow_natCast,mul_comm]
  rfl

theorem start_bound [Nontrivial E] (hp : 0 < p) (hR : 0 < R) (hH : 0 < H)
    (hD : 0 < D) (hC : 0 < C) (h₀ : 2*(D^Z)^(dim E)*D^p ≤ C^p)
    (h : C * average μ p u o R ≤ H) :
    (∫ x in ball o R, |u x|^p ∂μ) ≤ target μ p R H Z D := by
  have hv := unit_pos μ
  have hm := avg_nn μ p u o R
  have h₁ := (mul_le_mul_of_nonneg_right h₀ (rpow_nonneg hm p)).trans
    ((mul_rpow hC.le hm).symm.trans_le (rpow_le_rpow (mul_nonneg hC.le hm) h hp.le))
  rw [avg_pow hp hR] at h₁
  rw [target_formula hR hH hD]
  field_simp at h₁ ⊢
  linarith only [h₁]

omit [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem moment_le_full (hp : 0 < p) (hk : 0 ≤ k) (hr : r ≤ R)
    (hu : Space (μ.restrict (ball o R)) p a u) :
    moment μ (ball o r) p k u ≤ ∫ x in ball o R, |u x|^p ∂μ := by
  refine (submoment hp hk le_rfl (ball_subset_ball hr) hu).trans
    (integral_mono (trunc_finite hp hk hu) hu.finite ?_)
  exact fun x => rpow_le_rpow (exc_nn u k x) (exc_le hk u x) hp.le

end NonLocalLib.Application.E4.Bound
