module
public import NonLocalLib.Kernel.PlaneSlab
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projected area of arbitrary Borel subsets of affine hyperplanes
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
variable {n : E} {a : ℝ} {J : Set E}

/-- Euclidean surface measure on an affine hyperplane, via translation
from the inner product volume of the orthogonal subspace. -/
def area (n : E) (a : ℝ) := Measure.map (lift n a) volume

theorem projected_area (hn : ‖n‖ = 1) (he : ‖e‖ = 1) (h : ⟪n,e⟫ ≠ 0)
    (a : ℝ) (hJ : MeasurableSet J) :
    volume (crossing e n a ⁻¹' J) = ENNReal.ofReal |⟪n,e⟫| * area n a J := by
  rw [area,Measure.map_apply (cont_lift n a).measurable hJ,← normal_slab hn h a hJ,
    oblique_slab he h a hJ,← mul_assoc,← ENNReal.ofReal_mul (abs_nonneg _),← abs_mul,
    mul_inv_cancel₀ h,abs_one,ENNReal.ofReal_one,one_mul]

theorem projected_measure (hn : ‖n‖ = 1) (he : ‖e‖ = 1) (h : ⟪n,e⟫ ≠ 0) (a : ℝ) :
    Measure.map (crossing e n a) volume = ENNReal.ofReal |⟪n,e⟫| • area n a := by
  ext J hJ
  rw [Measure.map_apply (cont_crossing e n a).measurable hJ,smul_apply,smul_eq_mul]
  exact projected_area hn he h a hJ

theorem projected_integral (hn : ‖n‖ = 1) (he : ‖e‖ = 1) (h : ⟪n,e⟫ ≠ 0) (a : ℝ)
    {f : E → ℝ} (hf : Measurable f) :
    (∫ z, f (crossing e n a z)) = |⟪n,e⟫| * ∫ x, f x ∂area n a := by
  rw [← integral_map (cont_crossing e n a).measurable.aemeasurable hf.aestronglyMeasurable,
    projected_measure hn he h a,integral_smul_measure,ENNReal.toReal_ofReal (abs_nonneg _),
    smul_eq_mul]

theorem projected_integrable (hn : ‖n‖ = 1) (he : ‖e‖ = 1) (h : ⟪n,e⟫ ≠ 0) (a : ℝ)
    {f : E → ℝ} (hf : Integrable f (area n a)) :
    Integrable (fun z => f (crossing e n a z)) volume := by
  have hm : Integrable f (Measure.map (crossing e n a) volume) := by
    rw [projected_measure hn he h a]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact hm.comp_measurable (cont_crossing e n a).measurable

theorem compact_area (n : E) (a : ℝ) (hJ : IsCompact J) :
    area n a J < ⊤ := by
  rw [area,Measure.map_apply (cont_lift n a).measurable hJ.measurableSet]
  have hi : Isometry (lift n a) := by
    refine Isometry.of_dist_eq fun x y => ?_
    rw [lift,lift,point,point,dist_add_right]
    rfl
  exact (hi.isClosedEmbedding.isCompact_preimage hJ).measure_lt_top

#print axioms projected_area
#print axioms projected_measure
#print axioms projected_integral
#print axioms projected_integrable
#print axioms compact_area

end NonLocalLib.Kernel.Slicing
