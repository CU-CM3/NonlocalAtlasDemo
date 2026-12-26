module

public import NonLocalLib.Application.E5RawWeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · Recovering an integral from the constant distribution

The primitive of an integrable function annihilating the derivatives
of time tests is affine. Its slope follows from the initial value.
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

theorem shorter {η : ℝ → ℝ} (hd : 0 < d) (hd' : d ≤ b)
    (hη : TimeTest 0 d η) (hi : IntervalIntegrable K volume 0 b)
    (hz : ∀ η, TimeTest 0 b η → (∫ t in (0:ℝ)..b, K t * η t) = 0) :
    (∫ t in (0:ℝ)..d, K t * η t) = 0 := by
  have hη' : TimeTest 0 b η := ⟨hη.1,fun t ht =>
    hη.2 t (fun h => ht ⟨h.1,h.2.trans_le hd'⟩)⟩
  have hi' : IntervalIntegrable (fun t => K t * η t) volume 0 b :=
    hi.mul_continuousOn hη.1.continuous.continuousOn
  have h₁ : IntervalIntegrable (fun t => K t * η t) volume 0 d :=
    hi'.mono_set (by rw [uIcc_of_le hd.le,uIcc_of_le (hd.le.trans hd')]; exact Icc_subset_Icc_right hd')
  have h₂ : IntervalIntegrable (fun t => K t * η t) volume d b :=
    hi'.mono_set (by rw [uIcc_of_le hd',uIcc_of_le (hd.le.trans hd')]; exact Icc_subset_Icc_left hd.le)
  have ht : (∫ t in d..b, K t * η t) = 0 := by
    rw [intervalIntegral.integral_of_le hd']
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [hη.2 _ (fun h => (not_lt_of_ge ht.1.le) h.2),mul_zero,Pi.zero_apply]
  have he := intervalIntegral.integral_add_adjacent_intervals h₁ h₂
  rw [ht,add_zero] at he
  exact he.trans (hz η hη')

theorem vanish (hb : 0 < b) (hi : IntervalIntegrable K volume 0 b)
    (h : ∀ η, TimeTest 0 b η → (∫ t in (0:ℝ)..b, K t * η t) = 0)
    (hd : 0 < d) (hd' : d ≤ b) :
    (∫ t in (0:ℝ)..d, K t) = 0 := by
  let H := (Ioc 0 b).indicator K
  let F := fun t => ∫ s in (0:ℝ)..t, H s
  have hH : Integrable H :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mp hi).integrable_indicator
      measurableSet_Ioc
  have hc : Continuous F := intervalIntegral.continuous_primitive
    (fun _ _ => hH.intervalIntegrable) 0
  have hz : F 0 = 0 := intervalIntegral.integral_same
  have he : F d = (∫ t in (0:ℝ)..d, K t) := by
    unfold F
    rw [intervalIntegral.integral_of_le hd.le,intervalIntegral.integral_of_le hd.le]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact indicator_of_mem (show t ∈ Ioc 0 b from ⟨ht.1,ht.2.trans hd'⟩) K
  rw [← he,← hz]
  symm
  apply constant hc hd
  intro η hη
  have ha : AbsolutelyContinuousOnInterval F 0 d :=
    (hH.intervalIntegrable (a := 0) (b := d)).absolutelyContinuousOnInterval_intervalIntegral
      left_mem_uIcc
  have hv : (∫ t in (0:ℝ)..d, deriv F t * η t) = 0 := by
    refine Eq.trans ?_ (shorter hd hd' hη hi h)
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(hH.intervalIntegrable (a := 0) (b := d)).ae_hasDerivAt_integral]
      with t ht ht'
    have h₁ : deriv F t = H t := (ht (uIoc_subset_uIcc ht') 0 left_mem_uIcc).deriv
    rw [uIoc_of_le hd.le] at ht'
    rw [h₁,show H t = K t from indicator_of_mem (show t ∈ Ioc 0 b from ⟨ht'.1,ht'.2.trans hd'⟩) K]
  rw [ha.integral_mul_deriv_eq_deriv_mul hη.1.contDiffOn.absolutelyContinuousOnInterval,
    hη.2 d (by simp),hη.2 0 (by simp),mul_zero,mul_zero,hv,sub_zero,sub_zero]

theorem affine (hb : 0 < b) (hi : IntervalIntegrable K volume 0 b)
    (h : ∀ η, TimeTest 0 b η → (∫ t in (0:ℝ)..b, K t * deriv η t) = 0) :
    ∃ c : ℝ, ∀ d, 0 < d → d ≤ b → (∫ t in (0:ℝ)..d, K t) = c*d := by
  obtain ⟨c,hc⟩ := test_constant hb hi h
  refine ⟨c,?_⟩
  intro d hd hd'
  have h' := vanish hb (hi.sub (intervalIntegrable_const (c := c))) hc hd hd'
  have ht : IntervalIntegrable K volume 0 d :=
    hi.mono_set (by rw [uIcc_of_le hd.le,uIcc_of_le hb.le]; exact Icc_subset_Icc_right hd')
  rw [intervalIntegral.integral_sub ht intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm d c] at h'
  exact sub_eq_zero.mp h'

#print axioms affine

end NonLocalLib.Application.E5Raw
