module
public import NonLocalLib.Kernel.FrameCompact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local and integrated directional discrepancies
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

/-- Integrated square of a scalar increment in a measured direction. -/
def err (A : E → F) (r : ℝ) (w : E → F) (ξ x : E) :=
  ⟪w (x + r • ξ) - w x, A ξ⟫ ^ 2

def localError (μ : Measure E) (A : E → F) (r : ℝ) (w : E → F) (x : E) :=
  ∫ ξ, err A r w ξ x ∂μ

def fieldError (μ : Measure E) (U : Set E) (A : E → F) (r : ℝ) (w : E → F) :=
  ∫ ξ, (∫ x in U, err A r w ξ x) ∂μ

omit [Measure.IsAddHaarMeasure (volume : Measure E)] [IsFiniteMeasure μ] in
theorem Frame.err_meas (h : Frame μ A) (hw : Measurable w) (r : ℝ) :
    Measurable (Function.uncurry (err A r w)) := by
  have hm : Measurable (fun p : E × E => w (p.2+r • p.1) - w p.2) :=
    (hw.comp (by fun_prop : Measurable (fun p : E × E => p.2+r • p.1))).sub
      (hw.comp measurable_snd)
  have hn : Measurable (fun p : E × E => ⟪w (p.2+r • p.1) - w p.2,A p.1⟫) :=
    continuous_inner.measurable.comp (hm.prodMk (h.measurable.comp measurable_fst))
  exact hn.pow_const 2

omit [BorelSpace F] [FiniteDimensional ℝ F] [IsFiniteMeasure μ] in
theorem Frame.err_bound (h : Frame μ A) (hb : ∀ᵐ y, ‖w y‖ ≤ M)
    (x : E) (hr : 0 < r) :
    ∀ᵐ ξ ∂μ, ‖err A r w ξ x‖ ≤ (M + ‖w x‖)^2 := by
  filter_upwards [h.unit,h.moved hb x hr] with ξ hξ he
  rw [err, Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hξ).trans
      ((norm_sub_le _ _).trans (add_le_add he le_rfl)))

theorem Frame.err_int (h : Frame μ A) (hw : Measurable w)
    (hb : ∀ᵐ y, ‖w y‖ ≤ M) (x : E) (hr : 0 < r) :
    Integrable (fun ξ => err A r w ξ x) μ :=
  (integrable_const _).mono'
    ((h.err_meas hw r).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (h.err_bound hb x hr)

theorem Frame.err_prod (h : Frame μ A) [IsFiniteMeasure (volume.restrict U)]
    (hw : Measurable w) (hM : 0 ≤ M) (hb : ∀ᵐ y, ‖w y‖ ≤ M) (hr : 0 < r) :
    Integrable (Function.uncurry (err A r w)) (μ.prod (volume.restrict U)) := by
  rw [← integrable_swap_iff]
  refine (integrable_const ((M+M)^2)).mono'
    ((h.err_meas hw r).comp measurable_swap).aestronglyMeasurable ?_
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le ((h.err_meas hw r).comp measurable_swap).norm
    measurable_const)).mpr
  filter_upwards [ae_restrict_of_ae hb] with x hx
  filter_upwards [h.err_bound hb x hr] with ξ hξ
  exact hξ.trans (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hx) 2)

#print axioms Frame.err_meas
#print axioms Frame.err_bound
#print axioms Frame.err_int
#print axioms Frame.err_prod

end NonLocalLib.Kernel.Observation
