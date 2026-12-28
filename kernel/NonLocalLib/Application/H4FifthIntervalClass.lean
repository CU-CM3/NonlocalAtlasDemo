module

public import NonLocalLib.Application.H4FifthInterval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Classical differentiation of the full interval expansions
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → ℝ → ℝ} {β a t : ℝ}
open Real Modes
namespace Interval
variable {a b z : ℝ} {ρ : ℝ → ℝ} {μ : ℕ → ℝ} {f : ℕ → Icc a b → ℝ}

namespace Expansion

variable (d : Expansion a b ρ μ f)

def solution (d : Expansion a b ρ μ f) (P : Measure Ω) (U : Ω → ℝ → ℝ) (t z : ℝ) :=
  d.data.solution P U (t,d.view z)

def applied (d : Expansion a b ρ μ f) (P : Measure Ω) (U : Ω → ℝ → ℝ) (t z : ℝ) :=
  d.data.applied P U (t,d.view z)

def twice (d : Expansion a b ρ μ f) (P : Measure Ω) (U : Ω → ℝ → ℝ) (t z : ℝ) :=
  d.data.twice P U (t,d.view z)

def rate (d : Expansion a b ρ μ f) (P : Measure Ω) (U : Ω → ℝ → ℝ) (β t z : ℝ) :=
  d.data.rate P U β (t,d.view z)

theorem first_classical (H : Stable P U β) (t : ℝ) :
    ClassicalOn a b ρ (d.solution P U t) (d.applied P U t) := by
  refine d.build (x:=d.data.coeff P U t) (y:=d.data.first P U t)
    (d.data.first_cont H t) (d.data.coeff_at H t) ?_
  intro n z
  rw [d.data.coeff_at H t n z,d.data.first_at H t n z]

theorem second_classical (H : Stable P U (1/2)) (ht : 0 < t) :
    ClassicalOn a b ρ (d.applied P U t) (d.twice P U t) := by
  have he : d.twice P U t = fun z => total (d.data.second P U t (d.view z)) :=
    funext fun _ => (d.data.total_second P U t _).symm
  rw [he]
  refine d.build (x:=d.data.first P U t) (y:=d.data.second P U t)
    (d.data.second_cont H t) (c:=fun n => -μ n * relax P U (μ n) t) ?_ ?_
  · intro n z
    rw [d.data.first_at H t n z,mul_assoc]
  intro n z
  rw [d.data.first_at H t n z,d.data.second_at H ht n z]

#print axioms first_classical
#print axioms second_classical

end Expansion
end Interval

end NonLocalLib.Application.H4.Fifth
