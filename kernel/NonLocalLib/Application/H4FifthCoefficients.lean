module

public import NonLocalLib.Application.H4FifthSpectralInput
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Computation of each projected state and operator value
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

variable [SecondCountableTopology D]
    {y : C(D,ℝ)} (h : Input B φ μ g y)

theorem state_test (H : Stable P U β) (t : ℝ) (n : ℕ) :
    coefficient B n ((h.wave H).state t) = relax P U (μ n) t * coefficient B n g := by
  apply h.modes.series_test n (h.data.coeff_cont H t) (fun _ => rfl)
    (c:=fun n => relax P U (μ n) t * coefficient B n g)
  intro m z
  rw [h.data.coeff_at H t m z,contribution,mul_assoc]

theorem first_test (H : Stable P U β) (t : ℝ) (n : ℕ) :
    coefficient B n (h.first H t) = -μ n * coefficient B n ((h.wave H).state t) := by
  rw [h.state_test H t n]
  apply h.modes.series_test n (h.data.first_cont H t) (fun _ => rfl)
    (c:=fun n => -μ n * (relax P U (μ n) t * coefficient B n g))
  intro m z
  rw [h.data.first_at H t m z,contribution]
  ring

theorem second_test (H : Stable P U (1/2)) (ht : 0 < t) (n : ℕ) :
    coefficient B n (h.second H t) = μ n ^ 2 * coefficient B n ((h.wave H).state t) := by
  rw [h.state_test H t n]
  apply h.modes.series_test n (h.data.second_cont H t) (fun _ => rfl)
    (c:=fun n => μ n ^ 2 * (relax P U (μ n) t * coefficient B n g))
  intro m z
  rw [h.data.second_at H ht m z,contribution]
  ring

theorem initial [ν.IsOpenPosMeasure] (H : Stable P U β) :
    (h.wave H).state 0 = g := by
  apply complete B
  intro n
  rw [h.state_test H 0 n,relax]
  simp only [NonLocalLib.Kernel.RandomTime.inverse_zero (H.clock.paths _),mul_zero,exp_zero,
    integral_const,probReal_univ,one_smul,one_mul]

theorem applied_initial [ν.IsOpenPosMeasure] (H : Stable P U β) :
    h.first H 0 = y := by
  apply complete B
  intro n
  rw [h.first_test H 0 n,h.initial H,h.generator n]

#print axioms initial
#print axioms applied_initial

end Input
end Unique

end NonLocalLib.Application.H4.Fifth
