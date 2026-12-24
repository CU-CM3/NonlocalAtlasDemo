module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Energy estimates with almost everywhere time derivatives
-/

public section
namespace NonLocalLib.Kernel.ACGrowth
open MeasureTheory Set Real

/-- Integrate a one-sided differential inequality satisfied only almost
everywhere. No derivative at the endpoints is assumed. -/
theorem gronwall {T k : ℝ} (hT : 0 ≤ T) {y : ℝ → ℝ}
    (ac : AbsolutelyContinuousOnInterval y 0 T)
    (diff : ∀ᵐ t ∂volume.restrict (Ioc 0 T), deriv y t ≤ k * y t) :
    y T ≤ Real.exp (k * T) * y 0 := by
  let w : ℝ → ℝ := fun t => Real.exp (-(k * t))
  have hw : AbsolutelyContinuousOnInterval w 0 T := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    unfold w
    fun_prop
  have hd : (fun t => deriv (y * w) t) ≤ᵐ[volume.restrict (Ioc 0 T)] 0 := by
    filter_upwards [diff, ae_restrict_mem (μ := volume) (s := Ioc 0 T) measurableSet_Ioc,
      ae_restrict_of_ae ac.ae_differentiableAt] with t h ht hd
    have hy := (hd (by rw [uIcc_of_le hT]; exact ⟨ht.1.le, ht.2⟩)).hasDerivAt
    have dw : HasDerivAt w (w t * (-k)) t := by
      simpa [w] using ((hasDerivAt_id' t).const_mul k).neg.exp
    change deriv (y * w) t ≤ 0
    rw [(hy.mul dw).deriv]
    have hp : 0 < w t := Real.exp_pos _
    linarith only [mul_le_mul_of_nonneg_right h hp.le]
  have hi := (ac.mul hw).integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hT] at hi
  have h := sub_nonpos.mp (hi.symm.trans_le (integral_nonpos_of_ae hd))
  simp only [Pi.mul_apply, w, mul_zero, Real.exp_zero, div_one, Real.exp_neg,
    ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h
  simpa only [mul_comm] using h

/-- Dissipation in a stronger norm absorbs the mixed term. -/
theorem mixed {ξ C v d s : ℝ} (hξ : 0 < ξ)
    (h : v / 2 + ξ * s ^ 2 ≤ C * s * d) :
    v ≤ (C ^ 2 / (2 * ξ)) * d ^ 2 := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 2 * ξ)]
  nlinarith only [mul_le_mul_of_nonneg_left h hξ.le, sq_nonneg (2 * ξ * s - C * d)]

/-- Integrate a time-dependent coefficient that is only integrable.
The primitive B and the controlled quantity are absolutely continuous. -/
theorem variableRate {T : ℝ} (ht : 0 ≤ T) {y B : ℝ → ℝ}
    (hy : AbsolutelyContinuousOnInterval y 0 T) (hb : AbsolutelyContinuousOnInterval B 0 T)
    (hb0 : B 0 = 0)
    (diff : ∀ᵐ t ∂volume.restrict (Ioc 0 T), deriv y t ≤ deriv B t * y t) :
    y T ≤ Real.exp (B T) * y 0 := by
  obtain ⟨C, hC⟩ := hb.exists_bound
  have maps : MapsTo (-B) (uIcc 0 T) (Icc (-C) C) := by
    intro t h
    simpa only [mem_Icc, Pi.neg_apply, ← abs_le, abs_neg, ← Real.norm_eq_abs] using hC t h
  obtain ⟨_, lip⟩ := (Real.contDiff_exp (n := 1)).contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_Icc (-C) C) isCompact_Icc
  let w := Real.exp ∘ (-B)
  have hw : AbsolutelyContinuousOnInterval w 0 T :=
    lip.comp_absolutelyContinuousOnInterval maps hb.neg
  have hd : (fun t => deriv (y * w) t) ≤ᵐ[volume.restrict (Ioc 0 T)] 0 := by
    filter_upwards [diff, ae_restrict_mem (μ := volume) (s := Ioc 0 T) measurableSet_Ioc,
      ae_restrict_of_ae hy.ae_differentiableAt, ae_restrict_of_ae hb.ae_differentiableAt]
      with t h hmem dy db
    have mem : t ∈ uIcc 0 T := by rw [uIcc_of_le ht]; exact ⟨hmem.1.le, hmem.2⟩
    have dw : HasDerivAt w (w t * (-deriv B t)) t := (db mem).hasDerivAt.neg.exp
    change deriv (y * w) t ≤ 0
    rw [((dy mem).hasDerivAt.mul dw).deriv]
    have hp : 0 < w t := Real.exp_pos _
    linarith only [mul_le_mul_of_nonneg_right h hp.le]
  have hi := (hy.mul hw).integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le ht] at hi
  have h := sub_nonpos.mp (hi.symm.trans_le (integral_nonpos_of_ae hd))
  change y T * Real.exp (-(B T)) ≤ y 0 * Real.exp (-(B 0)) at h
  rw [hb0, neg_zero, Real.exp_zero, mul_one, Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)] at h
  rwa [mul_comm]

/-- Include a nonnegative cumulative dissipation in Y. Add the remaining
forcing budget F(T) − F(t) before using the integrating factor. This avoids
requiring a uniform bound on the instantaneous source or velocity. -/
theorem budget {T : ℝ} (ht : 0 ≤ T) {Y B F : ℝ → ℝ}
    (hy : AbsolutelyContinuousOnInterval Y 0 T)
    (hb : AbsolutelyContinuousOnInterval B 0 T) (hb0 : B 0 = 0)
    (hf : AbsolutelyContinuousOnInterval F 0 T) (hf0 : F 0 = 0)
    (diff : ∀ᵐ t ∂volume.restrict (Ioc 0 T), F t ≤ F T ∧ 0 ≤ deriv B t ∧
      deriv Y t ≤ deriv B t * Y t + deriv F t) :
    Y T ≤ Real.exp (B T) * (Y 0 + F T) := by
  let y := Y + ((fun _ : ℝ => F T) - F)
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => F T) 0 T := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    exact contDiffOn_const
  have ac : AbsolutelyContinuousOnInterval y 0 T := hy.add (hc.sub hf)
  have h : y T ≤ Real.exp (B T) * y 0 := by
    apply variableRate ht ac hb hb0
    filter_upwards [diff, ae_restrict_mem (μ := volume) (s := Ioc 0 T) measurableSet_Ioc,
      ae_restrict_of_ae hy.ae_differentiableAt, ae_restrict_of_ae hf.ae_differentiableAt]
      with t h hmem dy df
    have mem : t ∈ uIcc 0 T := by rw [uIcc_of_le ht]; exact ⟨hmem.1.le, hmem.2⟩
    have d : HasDerivAt y (deriv Y t + (0 - deriv F t)) t :=
      (dy mem).hasDerivAt.add ((hasDerivAt_const t (F T)).sub (df mem).hasDerivAt)
    rw [d.deriv]
    change _ ≤ deriv B t * (Y t + (F T - F t))
    linarith only [h.2.2, mul_nonneg h.2.1 (sub_nonneg.mpr h.1)]
  simpa [y, hf0] using h

end NonLocalLib.Kernel.ACGrowth
