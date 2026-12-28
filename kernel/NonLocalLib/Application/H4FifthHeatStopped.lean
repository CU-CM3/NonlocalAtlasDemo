module

public import NonLocalLib.Application.H4FifthHeatDomain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Stopped payoff from an ordinary continuous version of the L² heat orbit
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

/-- The ordinary killed payoff, for positive deterministic times,
is a continuous representative of the given L² heat flow at z. -/
def Ordinary (T : ℝ → Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν) (g : C(D,ℝ))
    (R : Measure Ξ) (X : Ξ × ℝ → D) (τ : Ξ → ℝ) (z : D) :=
  ∀ r > 0, ∃ x : C(D,ℝ), heat R X τ g r = x z ∧ embed ν x = T r (embed ν g)

namespace HeatData

variable (k : HeatData T B φ μ g y)

include k in
omit [SecondCountableTopology D] [ν.IsOpenPosMeasure] [IsProbabilityMeasure R] in
theorem ordinary_test (hp : Ordinary T g R X τ z) :
    Input.Deterministic B μ g R X τ z := by
  intro r hr
  obtain ⟨x,hx,hg⟩ := hp r hr
  exact ⟨x,hx,k.transition hr.le x hg⟩

-- claim: H4-t3-6@1
/-- The solution satisfies the Caputo equation for the true spatial
L² generator and equals the stopped payoff at each prescribed point.
The payoff input concerns deterministic, positive times alone. -/
theorem fractional (H : Stable P U β) (ht : 0 < t)
    (hp : Ordinary T g R X τ z) (hx : Measurable X) (hτ : Measurable τ) :
    let q := k.input.wave H
    q.state 0 = g ∧
    HasDerivAt q.state (q.velocity t) t ∧
    graph T (embed ν (q.state t)) (embed ν (conv (kernel β) q.velocity t)) ∧
    q.state t z = ∫ p : Ξ × Ω, killed X τ g (p.1,inverse (U p.2) t) ∂R.prod P := by
  refine ⟨k.input.initial H,((k.input.wave H).time H.order.1).derivative t ht,
    (k.spatial _ _).mpr ?_,?_⟩
  · intro n
    exact (k.input.test_class H).equation H.order n t ht
  exact k.input.data.stopped H (k.input.deterministic (k.ordinary_test hp)) hx hτ
    g.continuous.measurable (fun w => g.norm_coe_le_norm w) ht

#print axioms fractional

end HeatData
end Unique

end NonLocalLib.Application.H4.Fifth
