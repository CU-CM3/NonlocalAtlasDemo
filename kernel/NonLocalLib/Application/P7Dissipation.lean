module

public import NonLocalLib.Application.P7BondWork
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace NonLocalLib.Application.P7.Account.Motion

/-!
# P7 · Dissipation of stored and kinetic energy under a fixed load

Work is first integrated along individual bonds, where the maximum
history is absolutely continuous. Swapping endpoints then cancels both
copies of the kinetic and external-load work. No derivative of the
integrated energy is needed.
-/

variable {d : ℕ} {T s t : ℝ} (U : Motion d T) {μ : Measure (Space d)}
    [IsFiniteMeasure μ]

def Balances (μ : Measure (Space d)) (x : Space d) : Prop :=
  ∀ r ∈ Icc 0 T, U.v r x = 0 ∨ U.a r x = (∫ y, U.force r x y ∂μ) + U.b x

omit [IsFiniteMeasure μ] in
theorem work_integrable (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (mass : Integrable (Function.uncurry U.k) (μ.prod μ)) :
    Integrable (U.work s t) (μ.prod μ) := by
  have i : Integrable (fun z : Pair d × ℝ => U.power z.2 z.1)
      ((μ.prod μ).prod (volume.restrict (Ioc s t))) := by
    apply ((mass.const_mul (U.speed * U.q.bound)).comp_fst _).mono'
      U.powerMeas.aestronglyMeasurable
    filter_upwards [Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually
      (ae_restrict_mem measurableSet_Ioc)] with z hz
    exact U.power_bound _ _ z.2 ⟨hs.1.trans hz.1.le,hz.2.trans ht.2⟩
  exact i.integral_prod_left

variable (x : Space d)

omit [IsFiniteMeasure μ] in
theorem point_deriv (balance : U.Balances μ x) (mass : Integrable (U.k x) μ)
    (r : ℝ) (h : r ∈ Icc 0 T) :
    HasDerivAt (fun w => U.body w x) (∫ y, U.power r (x,y) ∂μ) r := by
  have m : Measurable (U.force r x) :=
    U.forceMeas.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  have i : Integrable (U.force r x) μ := (mass.const_mul U.q.bound).mono'
    m.aestronglyMeasurable (Eventually.of_forall fun y => U.force_bound _ y r)
  have e : (∫ y, U.power r (x,y) ∂μ) = ⟪U.v r x,∫ y, U.force r x y ∂μ⟫ :=
    (innerSL ℝ (U.v r x)).integral_comp_comm i
  have d := (((U.dv r h x).norm_sq).const_mul (1/2)).sub
    ((U.du r h x).inner ℝ (hasDerivAt_const r (U.b x)))
  simp only [inner_zero_right,zero_add] at d
  rw [e,show ⟪U.v r x,∫ y, U.force r x y ∂μ⟫ =
      1/2 * (2 * ⟪U.v r x,U.a r x⟫) - ⟪U.v r x,U.b x⟫ by
    rcases balance r h with h'|h'
    · simp [h']
    rw [h',inner_add_right]
    ring]
  exact d

theorem point_work (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (a : s ≤ t)
    (balance : U.Balances μ x) (mass : Integrable (U.k x) μ) :
    U.body t x - U.body s x = ∫ y, U.work s t (x,y) ∂μ := by
  have i : Integrable (fun z : Space d × ℝ => U.power z.2 (x,z.1))
      (μ.prod (volume.restrict (Ioc s t))) := by
    have m : Measurable (fun z : Space d × ℝ => U.power z.2 (x,z.1)) :=
      U.powerMeas.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    apply ((mass.const_mul (U.speed * U.q.bound)).comp_fst _).mono' m.aestronglyMeasurable
    filter_upwards [Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually
      (ae_restrict_mem measurableSet_Ioc)] with z hz
    exact U.power_bound _ _ z.2 ⟨hs.1.trans hz.1.le,hz.2.trans ht.2⟩
  have j : IntervalIntegrable (fun r => ∫ y, U.power r (x,y) ∂μ) volume s t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le a).mpr i.integral_prod_right
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr => U.point_deriv x balance mass r
      ((Icc_subset_Icc hs.1 ht.2) (by rwa [uIcc_of_le a] at hr))) j
  rw [intervalIntegral.integral_of_le a] at e
  rw [← e]
  exact (integral_integral_swap (f := fun y r => U.power r (x,y)) i).symm

theorem body_work (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (a : s ≤ t)
    (balance : ∀ᵐ z ∂μ, U.Balances μ z)
    (mass : Integrable (Function.uncurry U.k) (μ.prod μ))
    (finite : ∀ r ∈ Icc 0 T, Integrable (U.body r) μ) :
    (∫ z, U.body t z ∂μ) - (∫ z, U.body s z ∂μ) =
      ∫ z, U.work s t z ∂μ.prod μ := by
  rw [← integral_sub (finite t ht) (finite s hs),
    integral_prod _ (U.work_integrable hs ht mass)]
  apply integral_congr_ae
  filter_upwards [balance,mass.prod_right_ae] with z b h
  exact U.point_work z hs ht a b h

-- claim: P7-result-4@2
/-- Theorem 4, (14), pp. 207–208. For a nonnegative symmetric kernel,
the actual damaged pair potential plus kinetic energy minus the fixed
load term cannot increase. The finite measure includes the stationary
collar. The equation of motion is imposed wherever the point is moving. -/
theorem dissipation (balance : ∀ᵐ z ∂μ, U.Balances μ z)
    (mass : Integrable (Function.uncurry U.k) (μ.prod μ))
    (finite : ∀ r ∈ Icc 0 T, Integrable (U.body r) μ)
    (stored : ∀ r ∈ Icc 0 T, Integrable (U.potential r) (μ.prod μ)) :
    AntitoneOn (U.total μ) (Icc 0 T) := by
  intro s hs t ht a
  have i := U.work_integrable hs ht mass
  have j : (∫ z, U.potential t z ∂μ.prod μ) - (∫ z, U.potential s z ∂μ.prod μ) ≤
      -((∫ z, U.work s t z ∂μ.prod μ) + (∫ z, U.work s t z ∂μ.prod μ)) := by
    rw [← integral_sub (stored t ht) (stored s hs)]
    refine (integral_mono ((stored t ht).sub (stored s hs)) (i.add i.swap).neg
      (fun z => U.bondEstimate z.1 z.2 hs ht a)).trans_eq ?_
    simp only [Pi.neg_apply,Pi.add_apply,Function.comp_apply]
    have j : Integrable (fun z => U.work s t z.swap) (μ.prod μ) := i.swap
    rw [integral_neg,integral_add i j,integral_prod_swap]
  have e := U.body_work hs ht a balance mass finite
  unfold total
  linarith only [e,j]

#print axioms dissipation

end NonLocalLib.Application.P7.Account.Motion
end
