module
public import NonLocalLib.Kernel.TrajectoryWeak
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weak tests through a moving change of scale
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

/-- Pair a field with an integrable test at a fixed centre and scale. -/
def observed (x : E) (r : ℝ) (G w : E → F) : ℝ :=
  ∫ ξ, ⟪w (x + r • ξ), G ξ⟫

omit [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] in
/-- After changing variables, only the bounded body where the field is
supported is needed. There is no boundary regularity assumption. -/
theorem observed_eq (hU : MeasurableSet U) (hw : ∀ y ∉ U, w y = 0)
    (G : E → F) (x : E) (hr : 0 < r) :
    observed x r G w = (r ^ finrank ℝ E)⁻¹ *
      ∫ y in U, ⟪w y, G (r⁻¹ • (y-x))⟫ := by
  let b (y : E) := ⟪w y, G (r⁻¹ • (y-x))⟫
  have e : (∫ y, b y) = ∫ y in U, b y := by
    rw [← integral_indicator hU]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ U
    · rw [indicator_of_mem hy]
    rw [indicator_of_notMem hy]
    simp [b,hw y hy]
  have j := Measure.integral_comp_smul_of_nonneg (volume : Measure E)
    (fun z => b (x+z)) r (hR := hr.le)
  rw [integral_add_left_eq_self, e, smul_eq_mul] at j
  simpa only [observed,b,add_sub_cancel_left,inv_smul_smul₀ hr.ne'] using j

#print axioms observed_eq

end NonLocalLib.Kernel.Observation
