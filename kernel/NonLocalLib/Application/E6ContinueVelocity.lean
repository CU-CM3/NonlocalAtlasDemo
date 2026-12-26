module

public import NonLocalLib.Application.E6ContinueGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · One square-integrable velocity on the entire positive-time tail

Test the interpolant against all rectangles with finite spatial measure.
Weak compactness gives simultaneous agreement on every rectangle.
Fubini and localization then identify the desired primitive in each
time slice, with an exceptional spatial set allowed to depend on time.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {a s t : ℝ}
    {Z : ℝ → X → ℝ} {D : ℝ → ℝ}

abbrev Velocity (μ : Measure X) := Lp ℝ 2 (μ.prod (volume : Measure ℝ))

theorem int_small {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {S : Set Y}
    {u : Y → ℝ} (h : MemLp u 2 ν) (hS : ν S < ∞) : IntegrableOn u S ν := by
  have := isFiniteMeasure_restrict.mpr hS.ne
  exact (h.restrict S).integrable (by norm_num)

theorem rect_finite (a t : ℝ) {S : Set X} (hS : μ S < ∞) :
    (μ.prod volume) (S ×ˢ Ioc a t) < ∞ := by
  rw [Measure.prod_prod]
  exact ENNReal.mul_lt_top hS measure_Ioc_lt_top

theorem obs_int [SFinite μ] (V : Velocity μ) (a t : ℝ) {S : Set X} (hS : μ S < ∞) :
    IntegrableOn (fun x => ∫ r in Ioc a t, V (x,r)) S μ := by
  have h : Integrable V ((μ.restrict S).prod (volume.restrict (Ioc a t))) := by
    rw [Measure.prod_restrict]
    exact int_small (Lp.memLp _) (rect_finite _ _ hS)
  exact h.integral_prod_left

theorem obs_eq [SFinite μ] (V : Velocity μ) (a t : ℝ) {S : Set X}
    (hs : MeasurableSet S) (hS : μ S < ∞) :
    ⟪V, indicatorConstLp 2 (hs.prod measurableSet_Ioc) (rect_finite a t hS).ne (1:ℝ)⟫ =
      ∫ x in S, (∫ r in Ioc a t, V (x,r)) ∂μ := by
  rw [real_inner_comm,L2.inner_indicatorConstLp_one]
  exact setIntegral_prod _ (int_small (Lp.memLp _) (rect_finite _ _ hS))

structure Observation (μ : Measure X) (a : ℝ) where
  time : ℝ
  later : a < time
  region : Set X
  meas : MeasurableSet region
  small : μ region < ∞

theorem interpolate [SFinite μ] (h : Control μ a Z D) :
    ∃ V : Velocity μ, ‖V‖ ≤ √(D a) ∧
      ∀ i : Observation μ a, (∫ x in i.region, (∫ r in Ioc a i.time, V (x,r)) ∂μ) =
        ∫ x in i.region, Z i.time x-Z a x ∂μ := by
  classical
  let Y := fun i : Observation μ a =>
    indicatorConstLp 2 (i.meas.prod measurableSet_Ioc) (rect_finite a i.time i.small).ne (1:ℝ)
  let c := fun i : Observation μ a => ∫ x in i.region, Z i.time x-Z a x ∂μ
  have hp (s : Finset (Observation μ a)) :
      ∃ V : Velocity μ, ‖V‖ ≤ √(D a) ∧ ∀ i ∈ s, ⟪V,Y i⟫ = c i := by
    let A := s.image Observation.time
    have hA : ∀ t ∈ A, a < t := by
      intro t ht
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
      exact i.later
    obtain ⟨t,W,_,_,hw,he⟩ := nodes h A hA
    have hi := (memLp_two_iff_integrable_sq hw.meas.aestronglyMeasurable).mpr hw.finite
    let V : Velocity μ := hi.toLp W
    have eq : (V : X × ℝ → ℝ) =ᵐ[μ.prod volume] W := hi.coeFn_toLp
    refine ⟨V,Real.le_sqrt_of_sq_le ?_,?_⟩
    · rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      refine le_trans (le_of_eq (integral_congr_ae ?_))
        (hw.budget.trans (sub_le_self _ (h.positive t hw.start)))
      filter_upwards [eq] with z hz
      rw [Real.inner_apply,hz,sq]
    intro i hi'
    have hit : i.time ∈ A := Finset.mem_image_of_mem _ hi'
    unfold Y
    rw [obs_eq V a i.time i.meas i.small]
    unfold c
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (Measure.ae_ae_of_ae_prod eq)] with x hx
    exact (integral_congr_ae (ae_restrict_of_ae hx)).trans (he _ hit x)
  obtain ⟨V,hV,he⟩ := simultaneous Y c _ hp
  exact ⟨V,hV,fun i => (obs_eq V _ _ i.meas i.small).symm.trans (he i)⟩

theorem power_velocity [SigmaFinite μ] (h : Control μ a Z D) :
    ∃ V : Velocity μ, ‖V‖^2 ≤ D a ∧
      ∀ t ≥ a, ∀ᵐ x ∂μ, (∫ r in Ioc a t, V (x,r)) = Z t x-Z a x := by
  obtain ⟨V,hV,he⟩ := interpolate h
  refine ⟨V,(pow_le_pow_left₀ (norm_nonneg _) hV 2).trans_eq
    (Real.sq_sqrt (h.positive _ le_rfl)),?_⟩
  intro t ht
  rcases ht.eq_or_lt with h'|h'
  · simp [h']
  have hw := h.difference le_rfl h'.le
  exact ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ hS => obs_int V _ _ hS)
    (fun _ _ hS => int_small hw hS)
    (fun S hs hS => he ⟨t,h',S,hs,hS⟩)

#print axioms power_velocity

end NonLocalLib.Application.E6Continue
