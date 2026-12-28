module

public import NonLocalLib.Application.H4FifthIntervalOperator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# The Caputo and fourth-order equations as classical interval equations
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

-- claim: H4-t3-6@1
/-- The interval case of the differential equation in (3.19).
Each eigenfunction satisfies a divergence-form ODE, and the
infinite sum is differentiated in space as well as in time. -/
theorem fractional (H : Stable P U β) :
    let u := d.solution P U
    let v := d.applied P U
    let g := d.rate P U β
    (∀ z, u 0 z = ∑' n, f n (d.view z)) ∧
    (∀ t, u t a = 0 ∧ u t b = 0) ∧
    (∀ t, ClassicalOn a b ρ (u t) (v t)) ∧
    ∀ t > 0, ∀ z ∈ Ioo a b,
      HasDerivAt (fun s => u s z) (g t z) t ∧
      IntervalIntegrable (fun r => kernel β r • g (t-r) z) volume 0 t ∧
      conv (kernel β) (fun r => g r z) t = L ρ (u t) z := by
  refine ⟨fun _ => (d.data.initial H _).1,fun t =>
    ⟨(d.data.trace H (d.boundary (Or.inl rfl)) t).1,(d.data.trace H (d.boundary (Or.inr rfl)) t).1⟩,
    d.first_classical H,fun t ht z hz =>
    ⟨d.data.rate_deriv H _ ht,(d.data.caputo H _ ht).1,?_⟩⟩
  exact (d.data.caputo H _ ht).2.trans (d.once H t hz).symm

-- claim: H4-t4-4@1
/-- The variable-coefficient interval case of (4.14). Both applications
of the differential operator use ordinary spatial derivatives.
The traces use the continuous extensions from the interior. -/
theorem fourth (H : Stable P U (1/2)) :
    let u := d.solution P U
    let v := d.applied P U
    (∀ z, u 0 z = ∑' n, f n (d.view z)) ∧
    (∀ t, (u t a = 0 ∧ v t a = 0) ∧ (u t b = 0 ∧ v t b = 0)) ∧
    (∀ t > 0, ClassicalOn a b ρ (u t) (v t) ∧ ClassicalOn a b ρ (v t) (d.twice P U t)) ∧
    ∀ t > 0, ∀ z ∈ Ioo a b, HasDerivAt (fun s => u s z)
      ((1/√(π*t))*L ρ (u 0) z + L ρ (L ρ (u t)) z) t := by
  refine ⟨fun _ => (d.data.initial H _).1,fun t =>
    ⟨d.data.trace H (d.boundary (Or.inl rfl)) t,d.data.trace H (d.boundary (Or.inr rfl)) t⟩,
    fun t ht => ⟨d.first_classical H t,d.second_classical H ht⟩,fun t ht z hz => ?_⟩
  rw [d.once H 0 hz,d.iterated H ht hz]
  exact ((d.data.fourth_regularity H).2.2.2.2.2 t ht (d.view z)).2.2

#print axioms fractional
#print axioms fourth

end Expansion
end Interval

end NonLocalLib.Application.H4.Fifth
