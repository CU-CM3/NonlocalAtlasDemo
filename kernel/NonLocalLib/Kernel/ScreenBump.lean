module
public import NonLocalLib.Kernel.TraceThin
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth averages for the horizontal variation of a family of scalar primitives
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}

variable {s t K M : ℝ} {f g : E → ℝ} {y z : E}

def bubble (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hr : 0 < r) : ContDiffBump (0:E) :=
  ⟨r/2,r,by positivity,by linarith⟩

def pulse (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (hr : 0 < r) :=
  (bubble E hr).normed volume

theorem pulse_data (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (hr : 0 < r) :
    ContDiff ℝ 1 (pulse E hr) ∧ HasCompactSupport (pulse E hr) ∧
    Integrable (pulse E hr) volume ∧ (∫ y, pulse E hr y) = 1 ∧
    tsupport (pulse E hr) = closedBall 0 r :=
  ⟨(bubble E hr).contDiff_normed,(bubble E hr).hasCompactSupport_normed,
    (bubble E hr).integrable_normed,(bubble E hr).integral_normed,
    (bubble E hr).tsupport_normed_eq⟩

theorem pulse_bounds (hr : 0 < r) (x : E) :
    0 ≤ pulse E hr x ∧ pulse E hr x ≤
    (2:ℝ)^finrank ℝ E / (r^finrank ℝ E * volume.real (ball (0:E) 1)) := by
  have hb := (bubble E hr).normed_le_div_measure_closedBall_rOut volume 2
    (show r ≤ 2*(r/2) by linarith) x
  change pulse E hr x ≤ _ / volume.real (closedBall (0:E) r) at hb
  rw [← ball_scaling (0:E) hr]
  have hv : 0 < volume.real (ball (0:E) r) := by
    rw [ball_scaling (0:E) hr]; exact mul_pos (pow_pos hr _) (unit_ball_positive E)
  exact ⟨(bubble E hr).nonneg_normed _,hb.trans (div_le_div_of_nonneg_left
    (by positivity) hv (measureReal_mono ball_subset_closedBall measure_closedBall_lt_top.ne))⟩

def smoothScreen (f : E → ℝ) (hr : 0 < r) :=
  convolution f (pulse E hr) (ContinuousLinearMap.mul ℝ ℝ) volume

theorem screen_value (f : E → ℝ) (hr : 0 < r) (x : E) :
    smoothScreen f hr x = ∫ z, f z * pulse E hr (x-z) := rfl

#print axioms pulse_data
#print axioms pulse_bounds
#print axioms screen_value

end NonLocalLib.Kernel.Slicing
