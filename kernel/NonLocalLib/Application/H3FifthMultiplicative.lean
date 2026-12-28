module

public import NonLocalLib.Application.H3FifthWeak
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Primitives of a continuous one-sided multiplicative function
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
open Real
namespace Kinetic
variable {g : ℝ → ℝ} {κ a y : ℝ} {z : ℂ}

variable {F : ℝ → ℂ}

/-- Negative arguments are freely extended for continuity. Only the
nonnegative time half-line is subject to the semigroup law. -/
structure MultiplicativeTime (F : ℝ → ℂ) : Prop where
  continuous : Continuous F
  initial : F 0 = 1
  mul : ∀ t ≥ 0, ∀ s ≥ 0, F (t+s) = F t * F s

def primitive (F : ℝ → ℂ) (x : ℝ) := ∫ t in (0:ℝ)..x, F t

theorem MultiplicativeTime.primitive_derivative (h : MultiplicativeTime F) (x : ℝ) :
    HasDerivAt (primitive F) (F x) x :=
  intervalIntegral.integral_hasDerivAt_right (h.continuous.intervalIntegrable _ _)
    h.continuous.stronglyMeasurable.stronglyMeasurableAtFilter h.continuous.continuousAt

theorem MultiplicativeTime.nonzero (h : MultiplicativeTime F) :
    ∃ a > 0, primitive F a ≠ 0 := by
  by_contra! he
  have hz : HasDerivWithinAt (Function.const ℝ (0:ℂ)) (F 0) (Ici 0) 0 := by
    apply (h.primitive_derivative 0).hasDerivWithinAt.congr
    · intro x hx
      rcases eq_or_lt_of_le (show 0 ≤ x from hx) with rfl|hp
      · simp [primitive]
      exact (he x hp).symm
    simp [primitive]
  have hd := hz.derivWithin (uniqueDiffWithinAt_Ici _)
  rw [h.initial,derivWithin_const] at hd
  exact zero_ne_one hd

theorem MultiplicativeTime.shift (h : MultiplicativeTime F) (ha : 0 < a)
    (ht : 0 ≤ t) : primitive F (a+t) - primitive F t = primitive F a * F t := by
  have he : (∫ x in (0:ℝ)..a, F (x+t)) = ∫ x in (0:ℝ)..a, F x * F t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ha.le]
    exact fun x hx => h.mul x hx.1 t ht
  rw [intervalIntegral.integral_comp_add_right,zero_add,intervalIntegral.integral_mul_const] at he
  unfold primitive
  rw [← intervalIntegral.integral_add_adjacent_intervals (h.continuous.intervalIntegrable 0 t)
    (h.continuous.intervalIntegrable t (a+t)),add_sub_cancel_left,he]

#print axioms MultiplicativeTime.shift

end Kinetic

end NonLocalLib.Application.H3Fifth
