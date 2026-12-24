module

public import NonLocalLib.Kernel.Evolution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# High energy driven by a lower energy

A positive term in the growth rate can be paid for by dissipation
of a different quantity. Keeping both energies in the integrating
factor gives a uniform bound and an integrated dissipation estimate.
-/

public section
namespace NonLocalLib.Kernel.Evolution

open Real MeasureTheory Set Filter Topology

/-- If y′ + (K m′ − B) y ≤ −D with nonnegative y, m, D, the initial
energies alone control y and the time integral of D. -/
theorem coupledBound {T K B : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K) (hB : 0 ≤ B)
    {y m D : ℝ → ℝ}
    (hy : ContinuousOn y (Icc 0 T)) (hm : ContinuousOn m (Icc 0 T))
    (hD : ContinuousOn D (Icc 0 T))
    (pos : ∀ t ∈ Icc 0 T, 0 ≤ y t ∧ 0 ≤ m t ∧ 0 ≤ D t)
    (step : ∀ t ∈ Ioo 0 T, ∃ v w : ℝ, HasDerivAt y v t ∧ HasDerivAt m w t ∧
      v + (K*w-B)*y t ≤ -D t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    y t + (∫ r in (0:ℝ)..t, D r) ≤ exp (K*m 0 + B*T) * y 0 := by
  let F := fun r => K*m r + B*(T-r)
  let A := fun r => ∫ x in (0:ℝ)..r, D x
  let W := fun r => exp (F r) * y r + A r
  have prim : ContinuousOn A (Icc 0 T) := by
    have h : IntegrableOn D (uIcc 0 T) := by
      rw [uIcc_of_le hT]
      exact hD.integrableOn_Icc
    simpa only [A,uIcc_of_le hT] using intervalIntegral.continuousOn_primitive_interval h
  have cF : ContinuousOn F (Icc 0 T) :=
    (continuousOn_const.mul hm).add
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
  have low (r) (hr : r ∈ Icc 0 T) : 1 ≤ exp (F r) :=
    one_le_exp_iff.mpr (add_nonneg (mul_nonneg hK (pos r hr).2.1)
      (mul_nonneg hB (sub_nonneg.mpr hr.2)))
  have slope (r) (hr : r ∈ Ioo 0 T) : ∃ w, HasDerivAt W w r ∧ w ≤ 0 := by
    obtain ⟨v,w,dy,dm,h⟩ := step r hr
    have hr' := Ioo_subset_Icc_self hr
    have DF : HasDerivAt F (K*w-B) r := by
      convert (dm.const_mul K).add (((hasDerivAt_id' r).const_sub T).const_mul B) using 1
      ring
    have J := Icc_mem_nhds hr.1 hr.2
    have int : IntervalIntegrable D volume 0 r := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hr.1.le]
      exact hD.mono (Icc_subset_Icc_right hr.2.le)
    have DA : HasDerivAt A (D r) r := intervalIntegral.integral_hasDerivAt_right int
      ⟨_,J,hD.integrableOn_Icc.aestronglyMeasurable⟩ (hD.continuousAt J)
    refine ⟨_, ((DF.exp.mul dy).add DA),?_⟩
    nlinarith only [mul_le_mul_of_nonneg_left h (exp_pos (F r)).le,
      mul_le_mul_of_nonneg_right (low r hr') (pos r hr').2.2]
  have anti : AntitoneOn W (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (((continuous_exp.comp_continuousOn cF).mul hy).add prim)
    · rw [interior_Icc]
      intro r hr
      exact (slope r hr).choose_spec.1.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro r hr
      exact (slope r hr).choose_spec.1.deriv.trans_le (slope r hr).choose_spec.2
  have endpt := anti (left_mem_Icc.mpr hT) ht ht.1
  have est : y t ≤ exp (F t) * y t := le_mul_of_one_le_left (pos t ht).1 (low t ht)
  apply (add_le_add_left est _).trans
  simpa [W,F,A] using endpt

#print axioms coupledBound

end NonLocalLib.Kernel.Evolution
