module

public import NonLocalLib.Application.G8BarrierConcentration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform exponential upper tail for a ball with a fixed center
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Barrier
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open Voids ProbabilityTheory
variable {X E : Type*} [MeasurableSpace X] [MeasurableSpace E]
    {P : Measure X} {μ : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    {Z : ℕ → X → E} {n : ℕ} {S : Set E} {t b : ℝ}

variable [MetricSpace E] [BorelSpace E] [SecondCountableTopology E]
    {r A : ℝ} {d : ℕ}

def level (A : ℝ) (d : ℕ) := A*3^d * exp 1 + 1

omit [SecondCountableTopology E] in
theorem upper_tail (h : Sample P μ Z) (ha : Growth μ d A)
    (hr : 0 < r) (n : ℕ) (x : E) :
    P.real {ω | level A d * n * r^d ≤ hits (fun i => Z i ω) n (closedBall x (2*r))} ≤
      exp (-(n * r^d)) := by
  have hm : μ.real (closedBall x (2*r)) ≤ A*3^d*r^d := by
    apply (measureReal_mono (closedBall_subset_ball (show 2*r < 3*r by linarith only [hr]))).trans
    simpa only [mul_pow,← mul_assoc] using ha x (3*r) (by positivity)
  have he := chernoff h n (measurableSet_closedBall (x := x) (ε := 2*r)) 1
    (level A d * n * r^d)
  simp only [one_mul] at he
  apply he.trans
  apply exp_le_exp.mpr
  have hl := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hm (exp_pos 1).le) (Nat.cast_nonneg (α := ℝ) n)
  have hm' : 0 ≤ n * μ.real (closedBall x (2*r)) := by positivity
  unfold level
  linarith only [hl,hm']

end NonLocalLib.Application.G8.Barrier
