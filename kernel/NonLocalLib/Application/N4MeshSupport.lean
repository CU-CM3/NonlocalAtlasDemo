module

public import NonLocalLib.Application.N4MeshCompletion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compact supports and bounded representatives for convolution
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N4.Conforming
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6MildTests E6Conservation E12Energy E5Tests Module
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {s p L A B h C R ε : ℝ}
    {u v f g : E → ℝ} {Ω K : Set E} {x y z : E}

open E6Continue.Density


theorem integrable_bounded {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {ν : Measure X} [IsLocallyFiniteMeasure ν]
    {K : Set X} (hK : IsCompact K) {a : X → ℝ} (ha : Measurable a)
    (bound : ∀ x, |a x| ≤ B) (outside : ∀ x ∉ K, a x = 0) : Integrable a ν := by
  have hi : IntegrableOn a K ν := (integrableOn_const hK.measure_lt_top.ne (C := B)).mono'
    ha.aestronglyMeasurable (Eventually.of_forall fun x =>
      (Real.norm_eq_abs _).trans_le (bound x))
  apply (hi.integrable_indicator hK.measurableSet).congr
  refine Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx]
  rw [indicator_of_notMem hx,outside x hx]

theorem compact_error {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {ν : Measure X} [IsLocallyFiniteMeasure ν]
    {K : Set X} (hK : IsCompact K) {a : X → ℝ} {b : ℕ → X → ℝ}
    (ha : Measurable a) (hb : ∀ n, Measurable (b n))
    (ha' : ∀ x, |a x| ≤ B) (hb' : ∀ n x, |b n x| ≤ B)
    (out : ∀ x ∉ K, a x = 0) (out' : ∀ n x, x ∉ K → b n x = 0)
    (ht : ∀ᵐ x ∂ν, Tendsto (fun n => b n x) atTop (𝓝 (a x))) :
    Tendsto (fun n => ∫ x, (a x-b n x)^2 ∂ν) atTop (𝓝 0) := by
  let G := K.indicator fun _ => (B+B)^2
  have hi : Integrable G ν := (integrableOn_const hK.measure_lt_top.ne).integrable_indicator
    hK.measurableSet
  rw [← integral_zero X ℝ (μ := ν)]
  apply tendsto_integral_of_dominated_convergence G
    (fun n => ((ha.sub (hb n)).pow_const _).aestronglyMeasurable) hi
  · intro n
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ K
    · unfold G
      rw [indicator_of_mem hx,Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
        (add_le_add (ha' x) (hb' n x))) 2
    simp [G,hx,out x hx,out' n x hx]
  filter_upwards [ht] with x hx
  simpa using ((tendsto_const_nhds (x := a x)).sub hx).pow 2

theorem smooth_subset (μ : Measure E) [μ.IsAddHaarMeasure]
    {β : ContDiffBump (0:E)} (h : β.rOut ≤ R) :
    tsupport (smooth μ β u) ⊆ cthickening R (tsupport u) := by
  apply closure_minimal _ isClosed_cthickening
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := support_convolution_subset
    (μ := μ) (f := β.normed μ) (g := u) (ContinuousLinearMap.lsmul ℝ ℝ) hx
  rw [β.support_normed_eq,mem_ball,dist_zero_right] at hy
  apply mem_cthickening_of_dist_le _ z _ _ (subset_closure hz)
  rw [dist_eq_norm,add_sub_cancel_right]
  exact hy.le.trans h

end NonLocalLib.Application.N4.Conforming
