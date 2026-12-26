module

public import NonLocalLib.Application.E5RawAffine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · An endpoint identity at all differentiability points of a primitive

This permits a common exceptional set for the whole spatial test
space. No differentiability of the original trace is required.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Raw
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

open E6Continue E6Continue.Distribution
variable {b d c : ℝ} {K F g : ℝ → ℝ}

theorem slope_at_zero (hb : 0 < b) (hK : ContinuousAt K 0) (hi₀ : IntervalIntegrable K volume 0 b)
    (hc : ∀ d, 0 < d → d ≤ b → (∫ t in (0:ℝ)..d, K t) = c*d) :
    c = K 0 := by
  by_contra hn
  let ε := |c-K 0| / 2
  have hε : 0 < ε := half_pos (abs_pos.mpr (sub_ne_zero.mpr hn))
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hK ε hε
  let d := min b (δ/2)
  have hd₀ : 0 < d := lt_min hb (half_pos hδ)
  have hd₁ : d ≤ b := min_le_left _ _
  have hs : d < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  have he : ‖∫ t in (0:ℝ)..d, K t - K 0‖ ≤ ε * |d-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [uIoc_of_le hd₀.le] at ht
    rw [← dist_eq_norm]
    apply (hd (show dist t 0 < δ from ?_)).le
    rw [Real.dist_eq,sub_zero,abs_of_pos ht.1]
    exact ht.2.trans_lt hs
  have hi : IntervalIntegrable K volume 0 d :=
    hi₀.mono_set (by rw [uIcc_of_le hd₀.le,uIcc_of_le hb.le]; exact Icc_subset_Icc_right hd₁)
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const,hc d hd₀ hd₁,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm d (K 0),← sub_mul,
    Real.norm_eq_abs,abs_mul,abs_of_pos hd₀] at he
  exact (not_le.mpr (half_lt_self (abs_pos.mpr (sub_ne_zero.mpr hn))))
    (le_of_mul_le_mul_right he hd₀)

theorem recover (hb : 0 < b) (hF : ContinuousAt F 0)
    (hi : IntervalIntegrable F volume 0 b) (hg : IntervalIntegrable g volume 0 b)
    (h : ∀ η, TimeTest 0 b η →
      (∫ t in (0:ℝ)..b, F t * deriv η t) = ∫ t in (0:ℝ)..b, g t * η t)
    (hd : d ∈ Ioo (0:ℝ) b)
    (hf : HasDerivAt (fun r => ∫ t in (0:ℝ)..r, F t) (F d) d) :
    F 0 - F d = ∫ t in (0:ℝ)..d, g t := by
  let G := (Ioc 0 b).indicator g
  let P := fun r => ∫ t in (0:ℝ)..r, G t
  have hG : Integrable G :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mp hg).integrable_indicator
      measurableSet_Ioc
  have hp : Continuous P := intervalIntegral.continuous_primitive
    (fun _ _ => hG.intervalIntegrable) 0
  have hi' : IntervalIntegrable (fun t => F t + P t) volume 0 b :=
    hi.add (hp.intervalIntegrable _ _)
  obtain ⟨c,hc⟩ := affine hb hi' (by
    intro η hη
    have hη' := (contDiff_one_iff_deriv.mp hη.1).2
    have hk : IntervalIntegrable G volume 0 b := hG.intervalIntegrable
    have ha : AbsolutelyContinuousOnInterval P 0 b :=
      hk.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
    have he : (∫ t in (0:ℝ)..b, deriv P t * η t) = ∫ t in (0:ℝ)..b, g t * η t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hk.ae_hasDerivAt_integral] with t ht ht'
      have ht'' : deriv P t = G t := (ht (uIoc_subset_uIcc ht') 0 left_mem_uIcc).deriv
      rw [ht'',show G t = g t from indicator_of_mem (by rwa [uIoc_of_le hb.le] at ht') _]
    have hc : Continuous (fun t => P t * deriv η t) := hp.mul hη'
    have hf' : IntervalIntegrable (fun t => F t * deriv η t) volume 0 b :=
      hi.mul_continuousOn hη'.continuousOn
    simp only [add_mul]
    rw [intervalIntegral.integral_add hf' (hc.intervalIntegrable _ _),
      ha.integral_mul_deriv_eq_deriv_mul hη.1.contDiffOn.absolutelyContinuousOnInterval,
      hη.2 b (by simp),hη.2 0 (by simp),mul_zero,mul_zero,sub_zero,zero_sub,he,h η hη,add_neg_cancel])
  have hc₀ : c = F 0 := by
    have h' := slope_at_zero hb (hF.add hp.continuousAt) hi' hc
    simpa only [Pi.add_apply,P,intervalIntegral.integral_same,add_zero] using h'
  have hd' := intervalIntegral.integral_hasDerivAt_right (hp.intervalIntegrable 0 d)
    hp.stronglyMeasurable.stronglyMeasurableAtFilter hp.continuousAt
  have he : (fun r => c*r) =ᶠ[𝓝 d]
      fun r => (∫ t in (0:ℝ)..r, F t) + ∫ t in (0:ℝ)..r, P t := by
    filter_upwards [Ioo_mem_nhds hd.1 hd.2] with r hr
    have hi'' : IntervalIntegrable F volume 0 r :=
      hi.mono_set (by rw [uIcc_of_le hr.1.le,uIcc_of_le hb.le]; exact Icc_subset_Icc_right hr.2.le)
    rw [← hc r hr.1 hr.2.le,intervalIntegral.integral_add hi'' (hp.intervalIntegrable _ _)]
  have h₁ := ((hf.add hd').congr_of_eventuallyEq he).unique ((hasDerivAt_id' d).const_mul c)
  have h₂ : P d = ∫ t in (0:ℝ)..d, g t := by
    unfold P
    rw [intervalIntegral.integral_of_le hd.1.le,intervalIntegral.integral_of_le hd.1.le]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact indicator_of_mem (show t ∈ Ioc 0 b from ⟨ht.1,ht.2.trans hd.2.le⟩) g
  linarith only [h₁,h₂,hc₀]

#print axioms recover

end NonLocalLib.Application.E5Raw
