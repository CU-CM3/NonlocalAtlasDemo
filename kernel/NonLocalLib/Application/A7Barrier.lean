module

public import NonLocalLib.Kernel.ProfileJump
public import NonLocalLib.Application.A7FifthMeanDecay
public import NonLocalLib.Application.A7Modes
public import NonLocalLib.Application.A7FifthZeroDecay
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · A strictly superharmonic barrier for arbitrary jumps on a bounded set
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.A7.Fifth

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup
open Real Module

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {J : X → ℝ} {a A t : ℝ}

open Jump.Square ProfileFlow
variable {U : Set X} {d : X → ℝ} {b : ℝ}

variable {R : ℝ}

def cap (R : ℝ) (x : X) := (2*R^2+1) - ‖x‖^2

def barrier (U : Set X) (R : ℝ) := U.indicator (cap R)

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem cap_pos {x : X} (hx : ‖x‖ ≤ R) : 2*R^2+1 < 2*cap R x := by
  unfold cap
  nlinarith [norm_nonneg x]

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem barrier_abs (h : ∀ x ∈ U, ‖x‖ ≤ R) (x : X) :
    ‖barrier U R x‖ ≤ 2*R^2+1 := by
  unfold barrier
  rw [Real.norm_eq_abs]
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx,abs_of_pos (by linarith [cap_pos (h x hx),sq_nonneg R] : 0 < cap R x)]
    exact sub_le_self _ (sq_nonneg _)
  rw [indicator_of_notMem hx,abs_zero]
  positivity

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] in
theorem barrier_measurable (hU : IsOpen U) (R : ℝ) :
    Measurable (barrier U R) := by
  have h : Continuous (cap (X:=X) R) := by unfold cap; fun_prop
  exact h.measurable.indicator hU.measurableSet

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem barrier_pair (h : ∀ x ∈ U, ‖x‖ ≤ R) {x z : X} (hx : x ∈ U) (hz : z ≠ 0) :
    barrier U R (x-z) + barrier U R (x+z) < 2*cap R x := by
  have hc := cap_pos (h x hx)
  by_cases h₁ : x-z ∈ U
  · by_cases h₂ : x+z ∈ U
    · unfold barrier cap
      rw [indicator_of_mem h₁,indicator_of_mem h₂]
      nlinarith [parallelogram_law_with_norm ℝ x z,show 0 < ‖z‖^2 by positivity]
    have hj := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (barrier_abs h (x-z)))
    rw [show barrier U R (x+z) = 0 from indicator_of_notMem h₂ _,add_zero]
    exact hj.trans_lt hc
  rw [show barrier U R (x-z) = 0 from indicator_of_notMem h₁ _,zero_add]
  exact (le_abs_self _).trans_lt (((Real.norm_eq_abs _).symm.le.trans
    (barrier_abs h (x+z))).trans_lt hc)

end NonLocalLib.Application.A7.Fifth
