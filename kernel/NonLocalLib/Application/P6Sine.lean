module

public import NonLocalLib.Application.P6
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# P6 · Low frequencies and the uniform profile

Use the chord of sine on [0, π/2] to get an explicit lower bound.
For the uniform profile the remaining oscillations have a lower
bound from the derivative of (1 − cos s) / s.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P6Sine

open Real MeasureTheory Set NonLocalLib.Kernel.Periodic NonLocalLib.Application.P6

theorem lowSinc {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π/2) : 2/π ≤ sinc x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, sinc_zero, div_le_iff₀ pi_pos]
    linarith [Real.pi_gt_three]
  · rw [sinc_of_ne_zero h.ne', le_div_iff₀ h]
    exact mul_le_sin hx hx'

-- claim: P6-result-5@1
/-- Low-frequency case of Theorem 3. For a nonnegative kernel with
positive half-mass 1/2 and 0 < kδ ≤ 1/4, prove bδ(k) ≥ 4k directly
from the multiplier integral. This constant avoids the normalization
issue in the printed low-frequency bound. For singular profiles, the
intermediate and high-frequency bounds are still needed. -/
theorem lowFrequency {δ : ℝ} {ρ : ℝ → ℝ} (hm : HalfMass δ ρ)
    {k : ℤ} (hk : 0 < (k : ℝ)) (hδ : (k : ℝ)*δ ≤ 1/4) :
    4*(k : ℝ) ≤ factor δ ρ k := by
  let a := 2*π*(k : ℝ)
  have ha : 0 < a := by unfold a; positivity
  have hi : (∫ z in Ioc (0 : ℝ) δ, ρ z * (a * (2/π))) ≤
      ∫ z in Ioc (0 : ℝ) δ, ρ z / z * Real.sin (a * z) := by
    apply integral_mono_ae (hm.finite.mul_const _) (hm.integrable_ratio a)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    rw [sine_ratio ρ a hz.1]
    refine mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (lowSinc (mul_pos ha hz.1).le ?_) ha.le) (hm.nonneg z hz)
    apply (mul_le_mul_of_nonneg_left hz.2 ha.le).trans
    unfold a
    linarith only [mul_le_mul_of_nonneg_left hδ pi_pos.le]
  rw [integral_mul_const] at hi
  change _ ≤ 2 * ∫ z in Ioc (0 : ℝ) δ, ρ z / z * Real.sin (a*z)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (by norm_num : (0 : ℝ) ≤ 2))
  rw [← mul_assoc, hm.mass, one_mul]
  unfold a
  apply le_of_eq
  field_simp; ring
#print axioms lowFrequency

theorem integralLow {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π/2) :
    x * (2/π) ≤ ∫ t in (0 : ℝ)..x, sinc t := by
  have h := intervalIntegral.integral_mono_on (μ := volume) hx
    (intervalIntegrable_const (c := 2/π)) (continuous_sinc.intervalIntegrable 0 x)
    (fun t ht => lowSinc ht.1 (ht.2.trans hx'))
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using h

theorem integralHigh {x : ℝ} (hx : π/2 ≤ x) :
    1 - 2/π ≤ ∫ t in (0 : ℝ)..x, sinc t := by
  let q (s : ℝ) := (1 - cos s) / s
  let d (s : ℝ) := (sin s*s - (1 - cos s)) / s^2
  have hp : 0 < π/2 := half_pos pi_pos
  have hder (s : ℝ) (hs : s ∈ Icc (π/2) x) : HasDerivAt q (d s) s := by
    change HasDerivAt ((fun x => 1 - cos x) / fun x => x) (d s) s
    simpa only [d, neg_neg, mul_one] using
      (((Real.hasDerivAt_cos s).const_sub 1).div (hasDerivAt_id' s) (hp.trans_le hs.1).ne')
  have hdc : ContinuousOn d (Icc (π/2) x) :=
    ((continuous_sin.continuousOn.mul continuousOn_id).sub
      (continuousOn_const.sub continuous_cos.continuousOn)).div
      (continuousOn_id.pow 2) (fun s hs => pow_ne_zero _ (hp.trans_le hs.1).ne')
  have hd : IntervalIntegrable d volume (π/2) x := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hx]
  have hie := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx
    (show ContinuousOn q (Icc (π/2) x) from
      fun s hs => (hder s hs).continuousAt.continuousWithinAt)
    (fun s hs => hder s (Ioo_subset_Icc_self hs)) hd
  have hmon : (∫ t in π/2..x, d t) ≤ ∫ t in π/2..x, sinc t := by
    apply intervalIntegral.integral_mono_on hx hd (continuous_sinc.intervalIntegrable _ _)
    intro t ht
    have ht' := hp.trans_le ht.1
    rw [sinc_of_ne_zero ht'.ne']
    unfold d
    rw [sq, ← div_div, div_le_div_iff_of_pos_right ht', div_le_iff₀ ht']
    linarith only [cos_le_one t]
  rw [hie, show q (π/2) = 2/π by
    unfold q; rw [Real.cos_pi_div_two, sub_zero]; ring] at hmon
  have hq : 0 ≤ q x := div_nonneg (sub_nonneg.mpr (cos_le_one _)) (hp.trans_le hx).le
  have hl := integralLow hp.le le_rfl
  rw [show π/2*(2/π) = 1 by field_simp] at hl
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (continuous_sinc.intervalIntegrable 0 (π/2)) (continuous_sinc.intervalIntegrable (π/2) x)]
  linarith only [hmon, hq, hl]

theorem flatBound {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1)
    (k : ℤ) (hk : 1 ≤ (k : ℝ)) :
    1 - 2/π ≤ factor δ (fun _ => 1/(2*δ)) k := by
  let a := 2*π*(k : ℝ)
  have ha : 0 < a := by
    unfold a
    have : 0 < (k : ℝ) := by linarith
    positivity
  have he : factor δ (fun _ => 1/(2*δ)) k =
      δ⁻¹ * ∫ z in (0 : ℝ)..(a * δ), sinc z := by
    have hi : (∫ z in Ioc (0 : ℝ) δ, (1/(2*δ))/z * sin (a*z)) =
        ∫ z in Ioc (0 : ℝ) δ, (1/(2*δ)) * (a * sinc (a*z)) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      exact sine_ratio (fun _ => 1/(2*δ)) a hz.1
    change 2 * (∫ z in Ioc (0 : ℝ) δ, (1/(2*δ))/z * sin (a*z)) = _
    rw [hi, integral_const_mul, integral_const_mul, ← intervalIntegral.integral_of_le hd.le,
      intervalIntegral.mul_integral_comp_mul_left, mul_zero]
    ring
  rw [he, inv_mul_eq_div, le_div_iff₀ hd]
  rcases le_total (a*δ) (π/2) with h | h
  · refine le_trans ?_ (integralLow (mul_pos ha hd).le h)
    rw [show a*δ*(2/π) = 4*k*δ by unfold a; field_simp; ring]
    exact mul_le_mul_of_nonneg_right
      (by linarith [show (0 : ℝ) ≤ 2/π by positivity]) hd.le
  · exact (mul_le_of_le_one_right
      (sub_nonneg.mpr ((div_le_iff₀ pi_pos).mpr (by linarith [Real.pi_gt_three]))) hu).trans
        (integralHigh h)

-- claim: P6-result-1@1
/-- A kernel with a coercive Fourier energy. For the flat normalized
profile on the horizon, prove a uniform spectral gap and sum over all
positive modes with nonnegative modal masses. Opposite modes can be
paired for real fields. Parseval and the multiplier representation are
separate. The paper's noncoercive contrasting case is in P6.zeroMode. -/
theorem flatCoercive {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) (u : ℕ → ℝ)
    (hp : ∀ j, 0 ≤ u j) (hm : Summable u)
    (he : Summable (fun j : ℕ => factor δ (fun _ => 1/(2*δ)) ((j : ℤ)+1)^2 * u j)) :
    0 < 1 - 2/π ∧ (1-2/π)^2 * ∑' j, u j ≤
        ∑' j : ℕ, factor δ (fun _ => 1/(2*δ)) ((j : ℤ)+1)^2 * u j := by
  have hh : 0 < 1 - 2/π :=
    sub_pos.mpr ((div_lt_iff₀ pi_pos).mpr (by linarith [Real.pi_gt_three]))
  refine ⟨hh, ?_⟩
  rw [← tsum_mul_left]
  refine (hm.mul_left _).tsum_le_tsum (fun j => ?_) he
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.le (flatBound hd hu _ ?_) 2) (hp _)
  simp
#print axioms flatCoercive

end NonLocalLib.Application.P6Sine
