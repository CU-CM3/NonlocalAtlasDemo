module

public import NonLocalLib.Application.H4FifthStopMartingale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Killed Brownian transition of each interval mode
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
open Stop
variable {Ξ : Type*} [MeasurableSpace Ξ] {R : Measure Ξ} [IsProbabilityMeasure R]
    {τ : Ξ → ℝ} {X : Ξ × ℝ → ℝ} {z : Icc 0 M} {t : ℝ}

/-- A version with a finite first exit and paths continuous up to it. -/
structure Exit (R : Measure Ξ) (τ : Ξ → ℝ) (X : Ξ × ℝ → ℝ) (z : Icc 0 M) : Prop where
  motion : Brownian R τ X
  start : ∀ᵐ ω ∂R, X (ω,0) = z.val
  before : ∀ᵐ ω ∂R, ∀ r ≥ 0, r < τ ω → X (ω,r) ∈ Ioo 0 M
  boundary : ∀ᵐ ω ∂R, X (ω,τ ω) = 0 ∨ X (ω,τ ω) = M

def path (hM : 0 < M) (X : Ξ × ℝ → ℝ) (p : Ξ × ℝ) := projIcc 0 M hM.le (X p)

namespace Exit

variable (e : Exit R τ X z)
include e

omit [IsProbabilityMeasure R] in
theorem path_meas (hM : 0 < M) : Measurable (path hM X) :=
  continuous_projIcc.measurable.comp e.motion.measurable

-- claim: H4-t3-1@1
/-- The killed transition of each sine mode follows by stopping
a Gaussian martingale. The killed kernel is not a hypothesis. -/
theorem eigen (hM : 0 < M) (ht : 0 < t) (n : ℕ) :
    heat R (path hM X) τ (mode M n) t =
      exp (-eigenvalue M n*t) * mode M n z := by
  have hb : ∀ᵐ ω ∂R, sin (freq M n * X (ω,τ ω)) = 0 := by
    filter_upwards [e.boundary] with ω hω
    rcases hω with hi|hi
    · rw [hi,mul_zero,sin_zero]
    rw [hi,right_sin hM]
  have hs := e.motion.stopped_sine (freq M n) z.val ht e.start hb
  change _ = exp (-(freq M n)^2*t) * (amplitude M * sin (freq M n*z.val))
  rw [mul_left_comm,← hs,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [e.before] with ω hw
  change (if t < τ ω then mode M n (projIcc 0 M hM.le (X (ω,t))) else 0) = _
  by_cases ho : t < τ ω
  · rw [ite_eq_left ho,ite_eq_left ho,unclamp hM n (Ioo_subset_Icc_self (hw _ ht.le ho))]
    rfl
  rw [ite_eq_right ho,ite_eq_right ho,mul_zero]

#print axioms eigen

end Exit
end Sine
end Interval

end NonLocalLib.Application.H4.Fifth
