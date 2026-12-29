module
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Disintegrating ambient volume along any fixed unit direction
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}

abbrev Screen (e : E) := ↥(ℝ ∙ e)ᗮ

def point (e : E) (z : Screen e) (t : ℝ) : E := z.val + t • e

def axis (he : ‖e‖ = 1) : ℝ ≃ₗᵢ[ℝ] (ℝ ∙ e) where
  __ := LinearEquiv.toSpanNonzeroSingleton ℝ E e
    (norm_pos_iff.mp (he.symm ▸ zero_lt_one : 0 < ‖e‖))
  norm_map' := by
    intro t
    change ‖t • e‖ = _
    rw [norm_smul,he,mul_one]

def frame (he : ‖e‖ = 1) : (ℝ × Screen e) ≃ᵐ E :=
  (((axis he).toMeasurableEquiv.prodCongr (MeasurableEquiv.refl _)).trans
    (MeasurableEquiv.toLp 2 _)).trans
      (ℝ ∙ e).orthogonalDecomposition.symm.toMeasurableEquiv

theorem frame_apply (he : ‖e‖ = 1) (t : ℝ) (z : Screen e) :
    frame he (t,z) = point e z t := by
  change (ℝ ∙ e).orthogonalDecomposition.symm (WithLp.toLp 2 (axis he t,z)) = _
  rw [Submodule.orthogonalDecomposition_symm_apply]
  exact add_comm (t • e) (z.val)

theorem frame_volume (he : ‖e‖ = 1) :
    MeasurePreserving (frame he) (volume.prod volume) volume :=
  (ℝ ∙ e).orthogonalDecomposition.symm.measurePreserving.comp
    ((WithLp.volume_preserving_toLp _ _).comp
      ((axis he).measurePreserving.prod (MeasurePreserving.id volume)))

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : E → Y}

omit [NormedSpace ℝ Y] in
theorem split_integrable (he : ‖e‖ = 1) (hf : Integrable f volume) :
    Integrable (fun p : ℝ × Screen e => f (point e p.2 p.1)) (volume.prod volume) := by
  have h := (frame_volume he).integrable_comp_of_integrable hf
  exact h.congr (Eventually.of_forall fun p => congrArg f (frame_apply he p.1 p.2))

theorem split_integral (he : ‖e‖ = 1) (hf : Integrable f volume) :
    (∫ x, f x) = ∫ z : Screen e, ∫ t : ℝ, f (point e z t) := by
  refine ((frame_volume he).integral_comp' f).symm.trans ?_
  refine (integral_prod_symm _ ((frame_volume he).integrable_comp_of_integrable hf)).trans ?_
  simp only [Function.comp_apply,frame_apply]

#print axioms frame_apply
#print axioms frame_volume
#print axioms split_integrable
#print axioms split_integral

end NonLocalLib.Kernel.Slicing
