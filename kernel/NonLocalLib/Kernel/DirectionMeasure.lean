module
public import NonLocalLib.Kernel.TwoIntersections
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Calibrated Hausdorff measure on the sphere of directions
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
open Module
variable {k : ℕ}
variable {n : E} {J T : Set E} {N : E → E} {A : ℝ}

/-- Intrinsic surface measure on the subtype of unit vectors. -/
def directionMeasure (k : ℕ) (E : Type*) [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] : Measure (Directions E) :=
  ((surface k E).restrict (sphere (0:E) 1)).comap Subtype.val

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem direction_map (k : ℕ) :
    (directionMeasure k E).map Subtype.val =
      (surface k E).restrict (sphere (0:E) 1) := by
  have h := MeasurableEmbedding.subtypeVal
    (show MeasurableSet (sphere (0:E) 1) from isClosed_sphere.measurableSet)
  rw [directionMeasure,h.map_comap,Subtype.range_val,Measure.restrict_restrict
    isClosed_sphere.measurableSet,inter_self]

theorem direction_sfinite (hd : finrank ℝ E = k+1) :
    SFinite (directionMeasure k E) := by
  let := unit_tangent.sfinite hd
  unfold directionMeasure
  infer_instance

theorem direction_cosine (hd : finrank ℝ E = k+1) (hk : 0 < k) :
    CosineLaw k (directionMeasure k E) := by
  intro v hv
  have hm : Measurable (fun x : E => ENNReal.ofReal |⟪v,x⟫|) :=
    ENNReal.continuous_ofReal.measurable.comp
      (show Continuous (fun x : E => |⟪v,x⟫|) by fun_prop).measurable
  have hx := lintegral_map (μ:=directionMeasure k E) hm measurable_subtypeVal
  rw [direction_map] at hx
  rw [← hx]
  have h := (unit_tangent.coarea hd hv).2
  rw [sphere_count hd hk hv,weighted] at h
  simpa only [id_eq,real_inner_comm v] using h.symm

#print axioms direction_map
#print axioms direction_sfinite
#print axioms direction_cosine

end NonLocalLib.Kernel.Slicing
