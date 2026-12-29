module
public import NonLocalLib.Kernel.FrameCompact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cauchy comparison of two smoothed fields
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Observation
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  [FiniteDimensional ℝ F]
variable {U : Set E} {u : ℕ → E → F} {w G : E → F} {t : ℕ → ℝ} {r M : ℝ}
variable {μ : Measure E} [IsFiniteMeasure μ] {A : E → F} {x : E}

theorem Frame.avg_limit (h : Frame μ A) [IsFiniteMeasure (volume.restrict U)] (hU : MeasurableSet U)
    (hz : ∀ n y, y ∉ U → u n y = 0)
    (hu : ∀ n, Measurable (u n)) (hM : 0 ≤ M) (hb : ∀ n, ∀ᵐ y, ‖u n y‖ ≤ M)
    (hw : Tested U u) (ht : ∀ n, 0 < t n) (hr : 0 < r)
    (hv : Tendsto t atTop (𝓝 r)) :
    Tendsto (fun p : ℕ × ℕ => ∫ x in U, ‖average μ A (t p.1) (u p.1) x -
      average μ A (t p.2) (u p.2) x‖) atTop (𝓝 0) := by
  rw [← integral_zero (μ := volume.restrict U) (G := ℝ)]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ => M*μ.real univ+M*μ.real univ) (.of_forall fun p =>
      ((h.average_meas (hu p.1) _).sub (h.average_meas (hu p.2) _)).norm.aestronglyMeasurable)
    (.of_forall fun p => ?_) (integrable_const _) ?_
  · filter_upwards with x
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans (add_le_add (h.average_bound (hb p.1) x (ht _))
      (h.average_bound (hb p.2) x (ht _)))
  filter_upwards with x
  simpa only [dist_eq_norm] using cauchySeq_iff_tendsto_dist_atTop_0.mp
    (h.cauchy hU hz hu hM hb hw x ht hr hv)

#print axioms Frame.avg_limit

end NonLocalLib.Kernel.Observation
