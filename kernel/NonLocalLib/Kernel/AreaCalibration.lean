module
public import NonLocalLib.Kernel.CosineSphere
public import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalizing Hausdorff measure by intrinsic Euclidean volume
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

abbrev Model (k : ℕ) := EuclideanSpace ℝ (Fin k)

def omega (k : ℕ) := volume.real (ball (0:Model k) 1)

theorem omega_pos (k : ℕ) : 0 < omega k :=
  ENNReal.toReal_pos (measure_ball_pos volume (0:Model k) zero_lt_one).ne' measure_ball_lt_top.ne

/-- For all ambient spaces, use one coefficient per dimension.
This convention fixes k-dimensional volume on Euclidean k-planes. -/
def calibration (k : ℕ) : ℝ≥0∞ :=
  (Measure.addHaarScalarFactor (volume : Measure (Model k))
    (Measure.hausdorffMeasure (finrank ℝ (Model k))) : ℝ≥0∞)

def surface (k : ℕ) (E : Type*) [MetricSpace E] [MeasurableSpace E] [BorelSpace E] :=
  calibration k • (Measure.hausdorffMeasure (k:ℝ) : Measure E)

theorem model_surface (k : ℕ) : surface k (Model k) = volume := by
  have h := Measure.isAddLeftInvariant_eq_smul_of_regular (volume : Measure (Model k))
    (Measure.hausdorffMeasure (finrank ℝ (Model k)))
  have he : (Measure.hausdorffMeasure (k:ℝ) : Measure (Model k)) =
      Measure.hausdorffMeasure (finrank ℝ (Model k)) := by rw [finrank_euclideanSpace_fin]
  rw [surface,he]
  exact h.symm

def coordinates (hd : finrank ℝ E = k) :=
  ((stdOrthonormalBasis ℝ E).reindex (finCongr hd)).repr

theorem surface_eq (hd : finrank ℝ E = k) : surface k E = volume := by
  let L := (coordinates hd).symm
  have ha : Measure.map L (surface k (Model k)) = (volume : Measure E) := by
    rw [model_surface]; exact L.measurePreserving.map_eq
  rw [surface,Measure.map_smul _ L.continuous.measurable.aemeasurable,
    L.isometry.map_hausdorffMeasure (Or.inl (by positivity)),L.surjective.range_eq,
    Measure.restrict_univ] at ha
  exact ha

theorem omega_eq (hd : finrank ℝ E = k) : volume.real (ball (0:E) 1) = omega k := by
  have h := (coordinates hd).measurePreserving.measureReal_preimage
    (measurableSet_ball (x:=(0:Model k)) (ε:=1)).nullMeasurableSet
  rwa [LinearIsometryEquiv.preimage_ball,map_zero] at h

theorem cosine_normalization (hd : finrank ℝ E = k+1) (hk : 0 < k) (he : ‖e‖ = 1) :
    (∫ z : sphere (0:E) 1, |⟪e,z.val⟫| ∂(volume : Measure E).toSphere) =
      2 * omega k := by
  have hm := dim_screen he
  rw [spherical_cosine (by omega) he,omega_eq (show finrank ℝ (Screen e) = k by omega)]

#print axioms omega_pos
#print axioms model_surface
#print axioms surface_eq
#print axioms omega_eq
#print axioms cosine_normalization

end NonLocalLib.Kernel.Slicing
