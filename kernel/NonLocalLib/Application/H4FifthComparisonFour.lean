module

public import NonLocalLib.Application.H4FifthComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# The fourth-order problem tested against a complete Dirichlet system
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
namespace Unique
variable {D : Type*} [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D] [CompactSpace D]
    {ν : Measure D} [IsFiniteMeasure ν]
    {B : HilbertBasis ℕ ℝ (Lp ℝ 2 ν)} {φ : ℕ → C(D,ℝ)}
    {u v d e : ℝ × D → ℝ} {β t : ℝ} {μ : ℕ → ℝ} {f : ℕ → D → ℝ}
variable {g : C(D,ℝ)}

namespace Input

variable [SecondCountableTopology D] [ν.IsOpenPosMeasure] {y : C(D,ℝ)}
    (h : Input B φ μ g y)

theorem velocity_eq (H : Stable P U (1/2)) (ht : 0 < t) :
    (h.wave H).velocity t = (1 / √(π*t)) • y + h.second H t := by
  ext z
  change (h.wave H).velocity t z = (1 / √(π*t)) * y z + h.second H t z
  rw [(h.wave H).velocity_at ht z,h.second_at H t z,Data.twice,← half_value ht]
  have he : total (h.data.field z) = y z := by
    have h₀ : h.first H 0 z = total (h.data.field z) := by
      change h.data.applied P U (0,z) = _
      rw [Data.applied,avg_initial H]
    exact h₀.symm.trans (DFunLike.congr_fun (h.applied_initial H) z)
  rw [he,add_sub_cancel]

theorem four_tests (H : Stable P U (1/2)) :
    Fourth μ (coefficient B) (fun n s => (1/√(π*s)) * coefficient B n y)
      (h.wave H).state (h.wave H).velocity := by
  intro n t ht
  rw [h.velocity_eq H ht,map_add,map_smul,smul_eq_mul,h.second_test H ht]

-- claim: H4-t4-4@1
/-- Fourth-order uniqueness for the complete continuous eigenbasis.
A competing solution is tested by the projected differential equation
from two spatial integrations by parts. -/
theorem compare_fourth (H : Stable P U (1/2))
    (q : Wave (1/2) u d) (hz : ∀ z, u (0,z) = g z)
    (he : ∀ n s, 0 < s →
      (∫ z, φ n z * d (s,z) ∂ν) =
        (1/√(π*s)) * (∫ z, φ n z * y z ∂ν) + μ n ^ 2 * (∫ z, φ n z * u (s,z) ∂ν))
    (ht : 0 < t) (z : D) : u (t,z) = h.data.solution P U (t,z) := by
  have hi : q.state 0 = (h.wave H).state 0 := by
    rw [h.initial H]
    exact ContinuousMap.ext hz
  have hf : Fourth μ (coefficient B) (fun n s => (1/√(π*s)) * coefficient B n y)
      q.state q.velocity := by
    intro n s hs
    dsimp only
    rw [h.modes.integral,h.modes.integral,h.modes.integral]
    simp_rw [q.velocity_at hs]
    exact he n s hs
  have eq := Unique.fourth (complete B) q.state_curve.cont (h.wave H).state_curve.cont
    (q.time H.order.1).derivative ((h.wave H).time H.order.1).derivative
    hf (h.four_tests H) hi ht
  exact DFunLike.congr_fun eq z

#print axioms compare_fourth

end Input
end Unique

end NonLocalLib.Application.H4.Fifth
