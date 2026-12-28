module

public import NonLocalLib.Application.H4FifthHeatStopped
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# A genuine pair of spatial L² generator derivatives in the fourth-order equation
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
variable {T : ℝ → Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν} {y : C(D,ℝ)}
variable [SecondCountableTopology D] [ν.IsOpenPosMeasure]
    {Ξ W : Type*} [MeasurableSpace Ξ] [MeasurableSpace W]
    {R : Measure Ξ} [IsProbabilityMeasure R] {Q : Measure W} [IsProbabilityMeasure Q]
    {X : Ξ × ℝ → D} {τ : Ξ → ℝ} {Y : W → ℝ} {z : D}

open ProbabilityTheory

namespace HeatData

variable (k : HeatData T B φ μ g y)

-- claim: H4-t4-4@1
/-- The heat generator on the original spatial Hilbert space acts
twice on the half-order solution. Both graph memberships follow
from the initial graph pair and the absolute expansion of Lg. -/
theorem square (H : Stable P U (1/2)) (ht : 0 < t) :
    let q := k.input.wave H
    let v := k.input.first H
    let w := k.input.second H
    q.state 0 = g ∧ v 0 = y ∧
    graph T (embed ν (q.state t)) (embed ν (v t)) ∧
    graph T (embed ν (v t)) (embed ν (w t)) ∧
    HasDerivAt q.state ((1/√(π*t)) • y + w t) t ∧
    ∀ z, (∀ n, φ n z = 0) → ∀ r, q.state r z = 0 ∧ v r z = 0 := by
  refine ⟨k.input.initial H,k.input.applied_initial H,
    (k.spatial _ _).mpr (k.input.first_test H t),(k.spatial _ _).mpr ?_,?_,?_⟩
  · intro n
    rw [k.input.second_test H ht n,k.input.first_test H t n]
    ring
  · rw [← k.input.velocity_eq H ht]
    exact ((k.input.wave H).time H.order.1).derivative t ht
  intro z hz r
  exact k.input.data.trace H (z:=z) (fun n => by rw [contribution,hz n,mul_zero]) r

-- claim: H4-t4-1@1
/-- The spatial graph-square solution equals the inverse-time and
Brownian-time stopped expectations. The Brownian normalization is
variance 2t for the heat equation with generator Δ. -/
theorem brownian (H : Stable P U (1/2)) (ht : 0 < t)
    (hp : Ordinary T g R X τ z) (hx : Measurable X) (hτ : Measurable τ)
    (hm : Measurable Y) (hy : Q.map Y = gaussianReal 0 (2*t).toNNReal) :
    let q := k.input.wave H
    q.state t z = (∫ p : Ξ × Ω, killed X τ g (p.1,inverse (U p.2) t) ∂R.prod P) ∧
    q.state t z = (∫ p : Ξ × W, killed X τ g (p.1,|Y p.2|) ∂R.prod Q) := by
  have he := (k.fractional H ht hp hx hτ).2.2.2
  exact ⟨he,he.trans (H.stopped_clocks hx hτ g.continuous.measurable
    (fun w => g.norm_coe_le_norm w) ht hm hy)⟩

#print axioms square
#print axioms brownian

end HeatData
end Unique

end NonLocalLib.Application.H4.Fifth
