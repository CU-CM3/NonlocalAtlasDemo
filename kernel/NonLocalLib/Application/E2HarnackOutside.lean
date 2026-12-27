module

public import NonLocalLib.Application.E2HarnackInside
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E2 · Retain the entire negative tail beyond the ball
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

omit [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure]
omit [NormedSpace ℝ E]

theorem outer_credit (hp : 1 < p) (ha : 0 ≤ a) (hL : 0 ≤ L) (hR : 0 < R)
    (hx : x ∈ ball o R) (hy : y ∉ ball o R) (hc : Ramp o R (R/8) φ)
    (hK : shell a x y ≤ K₀ x y + K₀ y x ∧ K₀ x y + K₀ y x ≤ 2*L*shell a x y)
    (u : E → ℝ) :
    (2:ℝ)^(-a) * (weight p u φ x * side p a (fun z => -u z) o y) ≤
      crossing K₀ (gradient p u) (weight p u φ) (x,y) +
        loss a L 8 * (weight p u φ x * side p a u o y) := by
  have h₀ := adverse hp ha le_rfl (by norm_num : (1:ℝ) ≤ 8) hR le_rfl hc hx hy hL hK u
  have hb : 0 ≤ crossing K₀ (gradient p u) (weight p u φ) (x,y) +
        loss a L 8 * (weight p u φ x * side p a u o y) := by
    rw [add_comm];exact neg_le_iff_add_nonneg.mp h₀
  rcases le_or_gt (u x) 0 with h|h
  · rw [weight_off h,zero_mul,mul_zero]
    simpa only [weight_off h,zero_mul,mul_zero] using hb
  rcases le_or_gt 0 (u y) with h'|h'
  · have he : side p a (fun z => -u z) o y = 0 :=
      mul_eq_zero_of_right _ (burden_off hp h')
    rwa [he,mul_zero,mul_zero]
  have hxy : x ≠ y := by rintro rfl;exact hy hx
  have hd : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hd' : 0 < ‖o-y‖ := hR.trans_le (dist_out hy)
  have he : ‖x-y‖ ≤ 2*‖o-y‖ := by
    rw [← dist_eq_norm,← dist_eq_norm]
    have h₁ := dist_out hy
    rw [← dist_eq_norm] at h₁
    linarith [mem_ball.mp hx,dist_triangle x o y]
  have hk := (rpow_le_rpow_of_nonpos hd he (neg_nonpos.mpr ha)).trans hK.1
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) hd'.le] at hk
  have hw := weight_nn p u hc.pos x
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul hk (weak_sign hp h h') (burden_nn _ _ _) ((rad_nn _ _).trans hK.1)) hw
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by unfold loss;positivity)
    (mul_nonneg hw (side_nn _ _ _ _ _)))
  refine le_trans (le_of_eq ?_) hh
  simp only [side,shell,radial,burden,minus]
  ring

end NonLocalLib.Application.E2.Harnack
