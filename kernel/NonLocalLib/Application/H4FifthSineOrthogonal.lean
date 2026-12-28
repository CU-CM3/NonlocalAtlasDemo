module

public import NonLocalLib.Application.H4FifthSineIntegral
public import NonLocalLib.Application.H4FifthHeatDomain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# The normalized real L² sine family
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
open Real Modes NonLocalLib.Application.H4.Fifth.Unique
namespace Interval
namespace Sine
variable {M : ℝ} {ν : Measure (Icc 0 M)} [IsFiniteMeasure ν]

def family (ν : Measure (Icc 0 M)) [IsFiniteMeasure ν] (n : ℕ) : Lp ℝ 2 ν :=
  embed ν (mode M n)

theorem inner_family (ν : Measure (Icc 0 M)) [IsFiniteMeasure ν]
    (g : Lp ℝ 2 ν) (n : ℕ) : ⟪family ν n,g⟫ = ∫ z, mode M n z * g z ∂ν := by
  rw [family,embed,MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) ν (mode M n)] with z hz
  rw [hz,Real.inner_apply]

theorem orthonormal (hM : 0 < M) (hν : ν = domain hM) :
    Orthonormal ℝ (family ν) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_family]
  have he : (∫ z, mode M i z * family ν j z ∂ν) =
      ∫ z, mode M i z * mode M j z ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) ν (mode M j)] with z hz
    exact congrArg (mode M i z * ·) hz
  rw [he,hν]
  by_cases hh : i=j
  · rw [ite_eq_left hh,hh]
    exact norm_integral hM j
  rw [ite_eq_right hh]
  exact off_diagonal hM hh

#print axioms orthonormal

end Sine
end Interval

end NonLocalLib.Application.H4.Fifth
