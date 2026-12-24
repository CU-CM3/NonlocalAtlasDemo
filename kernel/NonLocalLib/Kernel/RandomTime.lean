module

public import NonLocalLib.Kernel.InverseClock
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Independent random times

A clock can be vector-valued. Its coordinates need not be independent.
All independence between the clock and the observed process is made
explicit by the ambient product measure.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.RandomTime
open MeasureTheory Set Filter Topology InverseClock

variable {Ω W E T : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
  [MeasurableSpace E] [MeasurableSpace T]
  {P : Measure Ω} {Q : Measure W} {Y : Ω × T → E} {R : W → T}

theorem sample_measurable (hy : Measurable Y) (hr : Measurable R) :
    Measurable (fun p : Ω × W => Y (p.1,R p.2)) :=
  hy.comp (measurable_fst.prodMk (hr.comp measurable_snd))

/-- Mix the spatial law over the whole clock law. This also works for
nonrectangular events of observations at several times. -/
theorem mix_event (P : Measure Ω) (Q : Measure W) [SFinite P] [SFinite Q]
    (hy : Measurable Y) (hr : Measurable R) {B : Set E} (hb : MeasurableSet B) :
    (P.prod Q) {p | Y (p.1,R p.2) ∈ B} =
      ∫⁻ r, P {ω | Y (ω,r) ∈ B} ∂Q.map R := by
  have hm : Measurable (fun r => P {ω | Y (ω,r) ∈ B}) := by
    exact measurable_measure_prodMk_right (μ := P) (hy hb)
  have he : MeasurableSet {p : Ω × W | Y (p.1,R p.2) ∈ B} :=
    (sample_measurable hy hr) hb
  rw [Measure.prod_apply_symm he, lintegral_map hm hr]
  rfl

/-- Bochner counterpart for bounded real payoffs, including killing. -/
theorem mix_integral (P : Measure Ω) (Q : Measure W)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {g : Ω × T → ℝ} {C : ℝ} (hg : Measurable g) (hr : Measurable R)
    (hb : ∀ p, |g p| ≤ C) :
    (∫ p : Ω × W, g (p.1,R p.2) ∂P.prod Q) =
      ∫ r, ∫ ω, g (ω,r) ∂P ∂Q.map R := by
  have hi : Integrable (fun p : Ω × W => g (p.1,R p.2)) (P.prod Q) :=
    (integrable_const C).mono' (sample_measurable hg hr).aestronglyMeasurable
      (Eventually.of_forall fun p => by simpa only [Real.norm_eq_abs] using hb (p.1,R p.2))
  have hm : Measurable (fun r => ∫ ω, g (ω,r) ∂P) :=
    (hg.stronglyMeasurable.integral_prod_left').measurable
  rw [integral_prod_symm _ hi, integral_map hr.aemeasurable hm.aestronglyMeasurable]

variable {U : W → ℝ → ℝ}

/-- One-time clock observation. No moment condition is imposed. -/
theorem inverse_measurable (hp : ∀ w, Path (U w))
    (hu : ∀ s ≥ 0, Measurable (fun w => U w s)) (t : ℝ) :
    Measurable (fun w => inverse (U w) t) := by
  apply measurable_of_Iic
  intro r
  by_cases hr : 0 ≤ r
  · have he : (fun w => inverse (U w) t) ⁻¹' Iic r = {w | t ≤ U w r} := by
      ext w
      exact (hp w).inverse_le_iff hr
    rw [he]
    exact measurableSet_le measurable_const (hu r hr)
  · have he : (fun w => inverse (U w) t) ⁻¹' Iic r = ∅ :=
      Set.eq_empty_of_forall_notMem fun w h => hr (((hp w).inverse_nonneg t).trans h)
    rw [he]
    exact MeasurableSet.empty

theorem inverse_zero {S : ℝ → ℝ} (hs : Path S) : inverse S 0 = 0 :=
  le_antisymm ((hs.inverse_le_iff le_rfl).mpr hs.start.ge) (hs.inverse_nonneg _)

/-- Strict increase of the clock forces convergence of its inverse at
the initial time. -/
theorem inverse_tendsto {S : ℝ → ℝ} (hs : Path S) :
    Tendsto (inverse S) (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hh := half_pos hε
  have hp : 0 < S (ε/2) := hs.start ▸ hs.rising le_rfl hh.le hh
  filter_upwards [gt_mem_nhds hp] with t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hs.inverse_nonneg _)]
  exact ((hs.inverse_le_iff hh.le).mpr ht.le).trans_lt (half_lt_self hε)

/-- A bounded semigroup trace continuous at zero retains its initial
value when evaluated at the independent inverse clock. -/
theorem initial_value (Q : Measure W) [IsProbabilityMeasure Q]
    (hp : ∀ w, Path (U w)) (hu : ∀ s ≥ 0, Measurable (fun w => U w s))
    {g : ℝ → ℝ} {C : ℝ} (hg : Measurable g) (hb : ∀ s ≥ 0, |g s| ≤ C)
    (hc : ContinuousWithinAt g (Ici 0) 0) :
    Tendsto (fun t => ∫ w, g (inverse (U w) t) ∂Q) (𝓝 0) (𝓝 (g 0)) := by
  have hlim (w) : Tendsto (fun t => g (inverse (U w) t)) (𝓝 0) (𝓝 (g 0)) :=
    hc.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨inverse_tendsto (hp w),
      Eventually.of_forall ((hp w).inverse_nonneg)⟩)
  have h := tendsto_integral_filter_of_dominated_convergence (μ := Q)
    (F := fun t w => g (inverse (U w) t)) (f := fun _ => g 0)
    (fun _ => C)
    (Eventually.of_forall fun t => (hg.comp (inverse_measurable hp hu t)).aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall fun w => by
      simpa only [Real.norm_eq_abs] using hb _ ((hp w).inverse_nonneg t))
    (integrable_const _) (Eventually.of_forall hlim)
  simpa using h

end NonLocalLib.Kernel.RandomTime
