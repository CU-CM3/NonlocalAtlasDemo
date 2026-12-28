module

public import NonLocalLib.Application.A7SmallSet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A7 · Shrinking indicators and the loss rate

Nonatomicity removes the variance correction in the small-ball
limit. No existence of an eigenfunction at the bottom is assumed.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.A7.Sixth

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup NonLocalLib.Application.A7.Fifth
open Jump.Square Real

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

theorem test_gap (k : Jump.Rate X) (hs : ∀ x y, k.k x y = k.k y x)
    (hn : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, 0 ≤ k.k x y) (hm : μ.real univ ≠ 0)
    {S : Set X} (hS : MeasurableSet S) (hp : 0 < μ.real S) {a : ℝ}
    (ha : ∀ᵐ x ∂μ, x ∈ S → (∫ y, k.k x y ∂μ) ≤ a) :
    beta μ k.k * (1-μ.real S/μ.real univ) ≤ a := by
  have hi : MemLp (S.indicator (fun _ => (1:ℝ))) 2 μ :=
    (memLp_const _).indicator hS.nullMeasurableSet
  let u := hi.toLp _
  have hu : (⇑u) =ᵐ[μ] S.indicator (fun _ => (1:ℝ)) := hi.coeFn_toLp
  obtain ⟨B,hB,_⟩ := square_action k k μ
  have h := RayleighFlow.test B zeroAverage (centered hm u u rfl)
  rw [beta_eq k hs B hB,indicator_norm hm u hS hu] at h
  have e := negative_form k hs _ _ (hB (u-center u))
  rw [shift] at e
  apply le_of_mul_le_mul_right _ hp
  linarith only [h,e,indicator_energy k hs hn u hS hu ha]

open Metric

variable [MetricSpace X] [OpensMeasurableSpace X] [NullSingletonClass μ]

theorem small (x : X) : Tendsto (fun r => μ.real (ball x r)) (𝓝[>] 0) (𝓝 0) := by
  let f := fun r => (ball x r).indicator (fun _ => (1:ℝ))
  have h : Tendsto (fun r => ∫ y, f r y ∂μ) (𝓝[>] 0) (𝓝 (∫ _ : X, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
    · exact Eventually.of_forall fun r =>
        (measurable_const.indicator measurableSet_ball).aestronglyMeasurable
    · exact Eventually.of_forall fun r => Eventually.of_forall fun y => by
        by_cases hy : y ∈ ball x r <;> simp [f,hy]
    · exact integrable_const _
    filter_upwards [show ∀ᵐ y ∂μ, y ≠ x by simp [ae_iff]] with y hy
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (dist_pos.mpr hy))] with r hr
    exact (indicator_of_notMem (show y ∉ ball x r from not_lt.mpr (le_of_lt hr)) _).symm
  simpa only [f,integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul,
    mul_one,integral_zero] using h

theorem local_bound (k : Jump.Rate X) (hs : ∀ x y, k.k x y = k.k y x)
    (hn : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, 0 ≤ k.k x y) (hm : μ.real univ ≠ 0)
    (x : X) (hp : ∀ r : ℝ, 0 < r → 0 < μ (ball x r))
    (hc : ∀ᵐ y ∂μ, ContinuousAt (fun u => k.k u y) x) :
    beta μ k.k ≤ (∫ y, k.k x y ∂μ) := by
  have hA : ContinuousAt (fun u => ∫ y, k.k u y ∂μ) x :=
    continuousAt_of_dominated
      (Eventually.of_forall fun u => (k.measurable.comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (Eventually.of_forall fun u => Eventually.of_forall (k.bound u)) (integrable_const _) hc
  by_contra! he
  obtain ⟨a,h₁,h₂⟩ := exists_between he
  obtain ⟨R,hR,hc'⟩ := Metric.eventually_nhds_iff_ball.mp
    (hA.eventually (gt_mem_nhds h₁))
  have hl : Tendsto (fun r => beta μ k.k * (1-μ.real (ball x r)/μ.real univ))
      (𝓝[>] 0) (𝓝 (beta μ k.k)) := by
    simpa using (((tendsto_const_nhds (x := (1:ℝ))).sub
      ((small (μ := μ) x).div_const (μ.real univ))).const_mul (beta μ k.k))
  apply h₂.not_ge
  apply le_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR)] with r hr hr'
  have hp' := ENNReal.toReal_pos (hp r hr).ne' (measure_ne_top μ _)
  exact test_gap k hs hn hm measurableSet_ball hp'
    (Eventually.of_forall fun z hz => (hc' z (ball_subset_ball (le_of_lt hr') hz)).le)

#print axioms local_bound

end NonLocalLib.Application.A7.Sixth
