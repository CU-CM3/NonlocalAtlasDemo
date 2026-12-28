module

public import NonLocalLib.Application.H4FifthTransition
public import NonLocalLib.Application.H4FifthComparisonFour
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Representation of the unique projected solutions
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
    {Ξ W : Type*} [MeasurableSpace Ξ] [MeasurableSpace W]
    {R : Measure Ξ} [IsProbabilityMeasure R] {Q : Measure W} [IsProbabilityMeasure Q]
    {X : Ξ × ℝ → D} {τ : Ξ → ℝ} {Y : W → ℝ} {z : D}

open ProbabilityTheory

/-- The deterministic transition has the usual L² spectral multiplier.
The spatial process may be projected to the closure after it exits. -/
def Deterministic (B : HilbertBasis ℕ ℝ (Lp ℝ 2 ν)) (μ : ℕ → ℝ) (g : C(D,ℝ))
    (R : Measure Ξ) (X : Ξ × ℝ → D) (τ : Ξ → ℝ) (z : D) :=
  ∀ s > 0, ∃ k : C(D,ℝ), heat R X τ g s = k z ∧
    ∀ n, coefficient B n k = exp (-μ n*s) * coefficient B n g

include h

omit [IsProbabilityMeasure R] in
theorem deterministic (hk : Deterministic B μ g R X τ z) :
    Data.HeatExpansion μ (contribution B φ g) z R X τ g := by
  intro s hs
  obtain ⟨k,he,hc⟩ := hk s hs
  exact he.trans (h.transition hs k hc z)

-- claim: H4-t3-1@1
/-- Any classical solution satisfying Green's identities equals
the killed inverse-time expectation from the given starting point,
under the deterministic semigroup's spectral action. -/
theorem unique_payoff (H : Stable P U β) (q : Wave β u d)
    (hz : ∀ z, u (0,z) = g z) (he : green β μ ν φ u d)
    (hk : Deterministic B μ g R X τ z) (hx : Measurable X) (hτ : Measurable τ) (ht : 0 < t) :
    u (t,z) = ∫ p : Ξ × Ω, killed X τ g (p.1,inverse (U p.2) t) ∂R.prod P := by
  rw [h.compare_fractional H q hz he ht z]
  exact h.data.stopped H (h.deterministic hk) hx hτ g.continuous.measurable
    (fun x => g.norm_coe_le_norm x) ht

-- claim: H4-t4-1@1
/-- With both Green tests and the Brownian marginal, the classical
fourth-order solution must equal the folded-time stopped expectation. -/
theorem unique_brownian (H : Stable P U (1/2)) (q : Wave (1/2) u d)
    (hz : ∀ z, u (0,z) = g z)
    (he : ∀ n s, 0 < s →
      (∫ z, φ n z * d (s,z) ∂ν) =
        (1/√(π*s)) * (∫ z, φ n z * y z ∂ν) + μ n ^ 2 * (∫ z, φ n z * u (s,z) ∂ν))
    (hk : Deterministic B μ g R X τ z) (hx : Measurable X) (hτ : Measurable τ)
    (ht : 0 < t) (hm : Measurable Y) (hy : Q.map Y = gaussianReal 0 (2*t).toNNReal) :
    u (t,z) = ∫ p : Ξ × W, killed X τ g (p.1,|Y p.2|) ∂R.prod Q := by
  rw [h.compare_fourth H q hz he ht z]
  exact (h.data.both_payoffs H (h.deterministic hk) hx hτ g.continuous.measurable
    (fun x => g.norm_coe_le_norm x) ht hm hy).2

#print axioms unique_payoff
#print axioms unique_brownian

end Input
end Unique

end NonLocalLib.Application.H4.Fifth
