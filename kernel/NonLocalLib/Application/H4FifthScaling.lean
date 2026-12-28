module

public import NonLocalLib.Application.H4FifthCompare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Stable scaling without assuming the law of the inverse process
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

namespace Stable
variable (H : Stable P U β) {r : ℝ}
include H

omit [IsProbabilityMeasure P] in
theorem first_pos (ω : Ω) : 0 < U ω 1 :=
  (H.clock.paths ω).start.symm.trans_lt
    ((H.clock.paths ω).rising le_rfl zero_le_one zero_lt_one)

omit [IsProbabilityMeasure P] in
theorem dilate (hr : 0 < r) (ha : 0 < a) :
    (∫ ω, Real.exp (-a * (r^(1/β) * U ω 1)) ∂P) = Real.exp (-(a^β)*r) := by
  have he : (a*r^(1/β))^β = a^β*r := by
    rw [Real.mul_rpow ha.le (by positivity),← Real.rpow_mul hr.le,
      one_div,inv_mul_cancel₀ H.order.1.ne',Real.rpow_one]
  have h := H.clock.at_one (a := a*r^(1/β)) (by positivity)
  simp only [he,neg_mul,mul_assoc] at h ⊢
  exact h

omit [IsProbabilityMeasure P] in
theorem event (hr : 0 < r) (ht : 0 < t) (ω : Ω) :
    r^(1/β) * U ω 1 < t ↔ r < (t / U ω 1)^β := by
  rw [← lt_div_iff₀ (H.first_pos ω)]
  have he : (r^(1/β))^β = r := by
    rw [← Real.rpow_mul hr.le,one_div,inv_mul_cancel₀ H.order.1.ne',Real.rpow_one]
  exact (Real.rpow_lt_rpow_iff (by positivity) (div_pos ht (H.first_pos ω)).le H.order.1).symm.trans
    (by rw [he])

-- claim: H4-t3-6@1
/-- The inverse stable law in the last integral in (3.20).
This is an equality of measures on all Borel sets for each t > 0. -/
theorem scaling (ht : 0 < t) :
    P.map (fun ω => inverse (U ω) t) = P.map (fun ω => (t / U ω 1)^β) := by
  apply H.compare ht ((measurable_const.div (H.clock.meas 1 zero_le_one)).pow_const β)
    (Eventually.of_forall fun ω => Real.rpow_pos_of_pos (div_pos ht (H.first_pos ω)) _)
  intro r hr
  exact H.tail ht hr (measurable_const.mul (H.clock.meas 1 zero_le_one))
    (Eventually.of_forall fun ω => mul_nonneg (by positivity) (H.first_pos ω).le)
    (fun _ ha => H.dilate hr ha) (Eventually.of_forall (H.event hr ht))

#print axioms scaling

end Stable

end NonLocalLib.Application.H4.Fifth
