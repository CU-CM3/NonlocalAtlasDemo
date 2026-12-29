module
public import NonLocalLib.Kernel.AreaCalibration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Euclidean one-dimensional surface measure is the ordinary Hausdorff length
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

theorem calibration_one : calibration 1 = 1 := by
  have he := surface_eq (show Module.finrank ℝ ℝ = 1 by simp)
  have hm := congrArg (fun μ : Measure ℝ => μ (Icc 0 1)) he
  simp only [surface,Nat.cast_one,hausdorffMeasure_real,smul_apply,smul_eq_mul,
    Real.volume_Icc,sub_zero,ENNReal.ofReal_one,mul_one] at hm
  exact hm

theorem surface_one (E : Type*) [MetricSpace E] [MeasurableSpace E] [BorelSpace E] :
    surface 1 E = (Measure.hausdorffMeasure 1 : Measure E) := by
  rw [surface,calibration_one,one_smul,Nat.cast_one]

#print axioms calibration_one
#print axioms surface_one

end NonLocalLib.Kernel.Slicing
