module
public import NonLocalLib.Kernel.FrameCompare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two physical scales control the distance between two fields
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

theorem Frame.avg_diff_int (h : Frame μ A) [IsFiniteMeasure (volume.restrict U)]
    (hw : Measurable w) (hw' : Measurable G)
    (hb : ∀ᵐ y, ‖w y‖ ≤ M) (hb' : ∀ᵐ y, ‖G y‖ ≤ M)
    {s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Integrable (fun x => ‖average μ A r w x - average μ A s G x‖) (volume.restrict U) := by
  refine (integrable_const (M * μ.real univ + M * μ.real univ)).mono'
    (((h.average_meas hw _).sub (h.average_meas hw' _)).norm.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact (norm_sub_le _ _).trans (add_le_add (h.average_bound hb x hr)
    (h.average_bound hb' x hs))

theorem Frame.compare_on (h : Frame μ A) [IsFiniteMeasure (volume.restrict U)]
    (hw : Measurable w) (hw' : Measurable G) (hM : 0 ≤ M)
    (hb : ∀ᵐ y, ‖w y‖ ≤ M) (hb' : ∀ᵐ y, ‖G y‖ ≤ M)
    {s c : ℝ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    (hc' : ∀ y, c * ‖y‖^2 ≤ ∫ ξ, ⟪y,A ξ⟫^2 ∂μ) :
    c * (∫ x in U, ‖w x - G x‖ ^ 2) ≤
      4*M * (∫ x in U, ‖average μ A r w x - average μ A s G x‖) +
      2 * (fieldError μ U A r w + fieldError μ U A s G) := by
  have a := h.avg_diff_int (U := U) hw hw' hb hb' hr hs
  have b := h.err_prod (U := U) hw hM hb hr
  have b' := h.err_prod (U := U) hw' hM hb' hs
  have i : Integrable (localError μ A r w) (volume.restrict U) := b.integral_prod_right
  have j : Integrable (localError μ A s G) (volume.restrict U) := b'.integral_prod_right
  rw [← integral_const_mul]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => mul_nonneg hc.le (sq_nonneg _))
    ((a.const_mul (4*M)).add ((i.add j).const_mul 2)) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_of_ae hb, ae_restrict_of_ae hb'] with x hx hy
    exact h.compare hw hw' hb hb' hr hs x hx hy hc'
  rw [integral_add' (a.const_mul _) ((i.add j).const_mul 2),integral_const_mul,
    integral_const_mul,integral_add' i j]
  unfold fieldError
  rw [integral_integral_swap b,integral_integral_swap b']
  rfl

#print axioms Frame.avg_diff_int
#print axioms Frame.compare_on

end NonLocalLib.Kernel.Observation
