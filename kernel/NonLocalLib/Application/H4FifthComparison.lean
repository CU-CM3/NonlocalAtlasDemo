module

public import NonLocalLib.Application.H4FifthCoefficients
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Uniqueness for the fractional problem with a complete L² eigenbasis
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

variable [SecondCountableTopology D] {y : C(D,ℝ)} (h : Input B φ μ g y)

theorem test_class (H : Stable P U β) :
    TestClass β μ (coefficient B) (h.wave H) := by
  intro t ht
  exact ⟨h.first H t,fun z => (h.data.caputo H z ht).2,fun n => h.first_test H t n⟩

/-- The projected relation on the scalar integral, without any
boundary value requirement for the integral itself. -/
def green (β : ℝ) (μ : ℕ → ℝ) (ν : Measure D) (φ : ℕ → C(D,ℝ)) (u d : ℝ × D → ℝ) :=
  ∀ n t, 0 < t →
    (∫ z, φ n z * conv (kernel β) (fun s => d (s,z)) t ∂ν) =
      -μ n * (∫ z, φ n z * u (t,z) ∂ν)

omit [SecondCountableTopology D] in
theorem test_of_green (hβ : β ∈ Ioo (0:ℝ) 1) (q : Wave β u d)
    (b : Represents B φ) (he : green β μ ν φ u d) :
    Fractional β μ (coefficient B) q.state q.velocity := by
  intro n t ht
  rw [b.integral,b.integral]
  simp_rw [q.caputo_at hβ ht]
  exact he n t ht

-- claim: H4-t3-1@1
/-- For a complete Dirichlet L² basis, any classical competitor obeying
the scalar Green tests is equal everywhere to the infinite inverse-time
series. No expansion of the competing solution is required. -/
theorem compare_fractional [ν.IsOpenPosMeasure] (H : Stable P U β)
    (q : Wave β u d) (hz : ∀ z, u (0,z) = g z) (he : green β μ ν φ u d)
    (ht : 0 < t) (z : D) : u (t,z) = h.data.solution P U (t,z) := by
  have hi : q.state 0 = (h.wave H).state 0 := by
    rw [h.initial H]
    exact ContinuousMap.ext hz
  have eq := fractional H.order.2 h.data.nonneg (complete B)
    (q.time H.order.1) ((h.wave H).time H.order.1)
    (test_of_green H.order q h.modes he) ((h.test_class H).equation H.order) hi ht
  exact DFunLike.congr_fun eq z

#print axioms compare_fractional

end Input
end Unique

end NonLocalLib.Application.H4.Fifth
