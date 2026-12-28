module

public import NonLocalLib.Application.H4FifthFourier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# The eigenfunction data of the original Cauchy problem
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

def contribution (B : HilbertBasis ℕ ℝ (Lp ℝ 2 ν)) (φ : ℕ → C(D,ℝ)) (g : C(D,ℝ))
    (n : ℕ) (z : D) := coefficient B n g * φ n z

/-- Continuous Dirichlet modes, a positive eigenvalue gap, an initial
generator value and the absolute uniform expansion of that value. -/
structure Input (B : HilbertBasis ℕ ℝ (Lp ℝ 2 ν)) (φ : ℕ → C(D,ℝ))
    (μ : ℕ → ℝ) (g y : C(D,ℝ)) : Prop where
  modes : Represents B φ
  gap : ∃ c > 0, ∀ n, c ≤ μ n
  generator : ∀ n, coefficient B n y = -μ n * coefficient B n g
  absolute : ∃ A : D → ℝ, TendstoUniformly
    (fun k z => ∑ n ∈ Finset.range k, |coefficient B n y * φ n z|) A atTop

namespace Input

variable {y : C(D,ℝ)} (h : Input B φ μ g y)

include h in
theorem data : Data μ (contribution B φ g) := by
  obtain ⟨A,hA⟩ := h.absolute
  refine ⟨h.gap,fun n => continuous_const.mul (φ n).continuous,A,?_⟩
  simp_rw [h.generator,mul_assoc] at hA
  exact hA

theorem wave (h : Input B φ μ g y) (H : Stable P U β) :
    Wave β (h.data.solution P U) (h.data.rate P U β) := by
  obtain ⟨M,hM,hb⟩ := h.data.bounded H
  exact ⟨h.data.state_cont H,⟨M,hM,fun p => (hb p).1⟩,
    fun _ => h.data.rate_cont H,h.data.rate_bound H,
    fun z _ => h.data.rate_deriv H z⟩

def first (h : Input B φ μ g y) (H : Stable P U β) (t : ℝ) : C(D,ℝ) :=
  ⟨fun z => h.data.applied P U (t,z),
    (h.data.applied_cont H).comp (continuous_const.prodMk continuous_id)⟩

def second (h : Input B φ μ g y) (H : Stable P U (1/2)) (t : ℝ) : C(D,ℝ) := by
  let w := h.data.second P U t
  exact ⟨fun z => total (w z),total.continuous.comp (h.data.second_cont H t)⟩

theorem second_at (H : Stable P U (1/2)) (t : ℝ) (z : D) :
    h.second H t z = h.data.twice P U (t,z) := h.data.total_second P U t z

#print axioms wave

end Input
end Unique

end NonLocalLib.Application.H4.Fifth
