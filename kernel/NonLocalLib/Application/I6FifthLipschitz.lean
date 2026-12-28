module

public import NonLocalLib.Application.I6FifthSmoothLift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mollifying Lipschitz functions without increasing the gradient bound
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
open scoped Convolution ContDiff
open ContinuousLinearMap InnerProductSpace
variable {d : ℕ} {k : ℝ≥0} {g : Plane d → ℝ}

theorem smooth_lip (b : ContDiffBump (0:Plane d)) (hg : LipschitzWith k g) :
    LipschitzWith k (b.normed volume ⋆[lsmul ℝ ℝ,volume] g) := by
  have hi : MeasureTheory.ConvolutionExists (b.normed volume) g (lsmul ℝ ℝ) volume :=
    b.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) b.continuous_normed
      hg.continuous.locallyIntegrable
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm,MeasureTheory.convolution,MeasureTheory.convolution,← integral_sub (hi x).integrable (hi y).integrable]
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono (((hi x).integrable.sub (hi y).integrable).norm)
    (b.integrable_normed.mul_const (k * dist x y)) ?_).trans_eq
  · rw [integral_mul_const,b.integral_normed,one_mul]
  intro t
  change ‖b.normed volume t * g (x-t) - b.normed volume t * g (y-t)‖ ≤ _
  rw [← mul_sub,norm_mul,Real.norm_of_nonneg (b.nonneg_normed t)]
  apply mul_le_mul_of_nonneg_left _ (b.nonneg_normed t)
  rw [← dist_eq_norm]
  exact (hg.dist_le_mul (x-t) (y-t)).trans_eq (by rw [dist_sub_right])

theorem approximate_lip (hg : LipschitzWith k g) {ε : ℝ} (he : 0 < ε) :
    ∃ f : Field d, (∀ x, dist (f.u x) (g x) ≤ ε) ∧ (∀ x, ‖f.grad x‖ ≤ k) := by
  let r := ε / (k+1)
  have hr : 0 < r := by unfold r; positivity
  let b : ContDiffBump (0:Plane d) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let z := b.normed volume ⋆[lsmul ℝ ℝ,volume] g
  have hz : ContDiff ℝ (1+1) z :=
    b.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      b.contDiff_normed hg.continuous.locallyIntegrable
  refine ⟨fullField hz,fun x => ?_,fun x => ?_⟩
  · apply ContDiffBump.dist_normed_convolution_le (φ := b) (μ := volume)
      hg.continuous.aestronglyMeasurable
    intro y hy
    have hp : dist y x < r := hy
    exact (hg.dist_le_mul y x).trans ((mul_le_mul (le_add_of_nonneg_right zero_le_one)
      hp.le dist_nonneg (by positivity)).trans_eq (mul_div_cancel₀ ε (by positivity)))
  change ‖(toDual ℝ (Plane d)).symm (fderiv ℝ z x)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact norm_fderiv_le_of_lipschitz ℝ (smooth_lip b hg)

#print axioms approximate_lip

end NonLocalLib.Application.I6.Graded.Fifth
