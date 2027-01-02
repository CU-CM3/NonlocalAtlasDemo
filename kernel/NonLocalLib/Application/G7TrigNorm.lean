module

public import NonLocalLib.Application.G7ProfileGraph
public import Mathlib.Analysis.Fourier.AddCircle
public import NonLocalLib.Application.G7Trig
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G7 · Uniform bounds through order three for the periodic witness
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G7.Endpoint

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Application.G7.Calder Real

def curvatureProfile (x : ℝ) := (2*π)^2 * (cos (2*π*x)-sin (2*π*x))

theorem second_value (x : ℝ) : deriv velocity x = curvatureProfile x := by
  have h := (hasDerivAt_id' x).const_mul (2*π)
  have he := ((h.cos.add h.sin).const_mul (2*π)).deriv
  simp only [Pi.add_def] at he
  unfold velocity curvatureProfile
  rw [he]
  ring

theorem third_value (x : ℝ) :
    deriv curvatureProfile x = -((2*π)^3)*(cos (2*π*x)+sin (2*π*x)) := by
  have h := (hasDerivAt_id' x).const_mul (2*π)
  have he := ((h.cos.sub h.sin).const_mul ((2*π)^2)).deriv
  simp only [Pi.sub_def] at he
  unfold curvatureProfile
  rw [he]
  ring

theorem derivative_bounds (x : ℝ) :
    |deriv trig x| ≤ 2*(2*π) ∧ |deriv (deriv trig) x| ≤ 2*(2*π)^2 ∧
    |deriv (deriv (deriv trig)) x| ≤ 2*(2*π)^3 := by
  have h1 : deriv trig = velocity := funext velocity_value
  have h2 : deriv velocity = curvatureProfile := funext second_value
  rw [h1,h2,third_value,velocity,curvatureProfile]
  have h3 := (abs_add_le (cos (2*π*x)) (sin (2*π*x))).trans (add_le_add
    (abs_cos_le_one _) (abs_sin_le_one _))
  have h4 := (abs_sub _ _).trans (add_le_add (abs_cos_le_one (2*π*x)) (abs_sin_le_one (2*π*x)))
  norm_num at h3 h4
  rw [abs_mul (2*π),abs_mul ((2*π)^2),abs_mul (-((2*π)^3)),abs_neg,abs_of_pos (by positivity : 0 < 2*π),
    abs_of_pos (by positivity : 0 < (2*π)^2),abs_of_pos (by positivity : 0 < (2*π)^3)]
  refine ⟨?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq (mul_comm _ _))
  · exact (mul_le_mul_of_nonneg_left h4 (by positivity)).trans (le_of_eq (mul_comm _ _))
  exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq (mul_comm _ _))

end NonLocalLib.Application.G7.Endpoint
