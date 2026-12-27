module

public import NonLocalLib.Application.E4BoundTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Pointwise comparison for pairs exiting the ball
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

omit [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem barrier_weight (hp : 1 < p) (ht : 0 < t-k) (hc : Ramp o r g φ)
    (u : E → ℝ) (x : E) :
    multiplier p (above u t) φ x ≤ (t-k)^(-(p-1)) * trunc p k u x := by
  have hp' := zero_lt_one.trans hp
  unfold multiplier above trunc
  apply (mul_le_of_le_one_right (nonneg _) (rpow_le_one (hc.pos x) (hc.top x) hp'.le)).trans
  by_cases hx : u x ≤ t
  · rw [clip,max_eq_right (sub_nonpos.mpr hx)]
    exact mul_nonneg (by positivity) (rpow_nonneg (nonneg _) _)
  have h₂ : t-k ≤ clip (u x-k) :=
    (sub_le_sub_right (le_of_not_ge hx) k).trans (le_max_left _ _)
  have h₃ : clip (u x-t) ≤ clip (u x-k) :=
    max_le_max (sub_le_sub_left (sub_pos.mp ht).le _) le_rfl
  rw [rpow_neg ht.le,← div_eq_inv_mul,le_div_iff₀ (rpow_pos_of_pos ht _),
    split_power hp (nonneg _),mul_comm]
  exact mul_le_mul (rpow_le_rpow ht.le h₂ (sub_nonneg.mpr hp.le)) h₃
    (nonneg _) (rpow_nonneg (nonneg _) _)

omit [MeasurableSpace E] in
theorem separated (hd : 1 ≤ d) (hR : 0 < R) (hr : r ≤ R) (ha : 0 ≤ a)
    (hx : x ∈ ball o r) (hy : y ∉ ball o r) (he : closedBall x (R/d) ⊆ ball o r) :
    radial a (x-y) ≤ (2*d)^a * radial a (o-y) := by
  have hd' := zero_lt_one.trans_le hd
  have h₁ : R/d < ‖x-y‖ := by
    by_contra! h
    exact hy (he (by simpa [mem_closedBall,dist_comm y x,dist_eq_norm] using h))
  have h₂ : 0 < ‖x-y‖ := (div_pos hR hd').trans h₁
  have h₃ : ‖o-x‖ < R := by simpa [dist_comm x o,dist_eq_norm] using (mem_ball.mp hx).trans_le hr
  have h₄ : ‖o-y‖ ≤ 2*d*‖x-y‖ := by
    have ht := norm_sub_le (o-x) (y-x)
    rw [sub_sub_sub_cancel_right,norm_sub_rev y x] at ht
    nlinarith only [ht,(div_lt_iff₀ hd').mp h₁,h₃,mul_le_mul_of_nonneg_right hd h₂.le]
  have h₅ : 0 < ‖o-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by
    intro h
    rw [← h] at hy
    exact hy (mem_ball_self (dist_nonneg.trans_lt (mem_ball.mp hx)))))
  have h := rpow_le_rpow h₅.le h₄ ha
  rw [mul_rpow (by positivity) h₂.le] at h
  rw [radial,radial,rpow_neg h₂.le,rpow_neg h₅.le,← div_eq_mul_inv,
    le_div_iff₀ (by positivity),inv_mul_le_iff₀ (by positivity),mul_comm (‖x-y‖^a)]
  exact h

theorem cross_upper (hp : 1 < p) (hk : 0 ≤ k) (ht : 0 < t-k)
    (hd : 1 ≤ d) (hR : 0 < R) (hr : r ≤ R) (ha : 0 ≤ a) (hc : Ramp o r (R/d) φ)
    (hx : x ∈ ball o r) (hy : y ∉ ball o r) (u : E → ℝ) :
    -cross p a u (multiplier p (above u t) φ) (x,y) ≤
      (2*(2*d)^a*(t-k)^(-(p-1))) * (trunc p k u x * far p a u o y) := by
  have hd' := zero_lt_one.trans_le hd
  have h₀ := PowerTest.exterior hp (u x-t) (u y-t) (hc.pos x)
  have hh : 0 ≤ multiplier p (above u t) φ x :=
    mul_nonneg (nonneg _) (rpow_nonneg (hc.pos _) _)
  have hy' : clip (u y-t)^(p-1) ≤ |u y|^(p-1) :=
    rpow_le_rpow (nonneg _) (exc_le (hk.trans (sub_pos.mp ht).le) u y) (sub_nonneg.mpr hp.le)
  have he : radial a (y-x) = radial a (x-y) := by unfold radial;rw [norm_sub_rev]
  have hg : gradient p u x y = flux p (u x-t) (u y-t) := by
    simp only [gradient,flux,sub_sub_sub_cancel_right]
  simp only [cross,crossing,he,hg,kernel]
  by_cases hn : φ x = 0
  · rw [multiplier,hn,zero_rpow (zero_lt_one.trans hp).ne',mul_zero,mul_zero,neg_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (trunc_pos _ _ _ _) (far_nn _ _ _ _ _))
  have hb := separated hd hR hr ha hx hy (hc.innerGap _ hn)
  have h₁ := mul_le_mul hb hy' (rpow_nonneg (nonneg _) _) ((rad_nn _ _).trans hb)
  have h₂ := mul_le_mul h₁ (barrier_weight hp ht hc u x) hh
    (mul_nonneg ((rad_nn _ _).trans hb) (rpow_nonneg (abs_nonneg _) _))
  have hz := mul_le_mul_of_nonneg_left h₀ (rad_nn a (x-y))
  simp only [far,multiplier,above] at h₂ ⊢
  linarith only [h₂,hz]

end NonLocalLib.Application.E4.Bound
