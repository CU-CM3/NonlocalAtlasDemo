module

public import NonLocalLib.Application.H4FifthIntervalSolution
public import NonLocalLib.Application.H4FifthBrownianAll
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Classical interval fourth-order dynamics with two time laws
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
open Real Modes NonLocalLib.Application.H4.Fifth.Unique
namespace Interval
variable {a b z : ℝ} {ρ : ℝ → ℝ} {μ : ℕ → ℝ} {φ : ℕ → C(Icc a b,ℝ)}
    {ν : Measure (Icc a b)} [IsFiniteMeasure ν]
    {B : HilbertBasis ℕ ℝ (Lp ℝ 2 ν)}
    {g y : C(Icc a b,ℝ)}
variable [ν.IsOpenPosMeasure] {Ξ : Type*} [MeasurableSpace Ξ]
    {R : Measure Ξ} [IsProbabilityMeasure R]
    {X : Ξ × ℝ → Icc a b} {τ : Ξ → ℝ}

open ProbabilityTheory

namespace Spectrum

variable (s : Spectrum a b ρ μ φ) (h : Input B φ μ g y)
include s h

-- claim: H4-t4-4@1
/-- The classical interval problem (4.14), with the prescribed
operator value y = Lg at time zero. Both stopped expectations
are derived from the deterministic transition kernel. -/
theorem fourth_payoff (H : Stable P U (1/2))
    (hz : z ∈ Ioo a b)
    (hk : Input.Kernel ν μ φ g R X τ (projIcc a b s.strict.le z))
    (hx : Measurable X) (hτ : Measurable τ) (ht : 0 < t)
    {W : Type*} [MeasurableSpace W] {Q : Measure W} [IsProbabilityMeasure Q]
    {Y : W → ℝ} (hm : Measurable Y) (hy : Q.map Y = gaussianReal 0 (2*t).toNNReal) :
    let u := (s.expansion h).solution P U
    let v := (s.expansion h).applied P U
    let w := (s.expansion h).twice P U
    (∀ x, u 0 x = g (projIcc a b s.strict.le x)) ∧
    (∀ x, v 0 x = y (projIcc a b s.strict.le x)) ∧
    (∀ q, (u q a = 0 ∧ v q a = 0) ∧ (u q b = 0 ∧ v q b = 0)) ∧
    (ClassicalOn a b ρ (u t) (v t) ∧ ClassicalOn a b ρ (v t) (w t)) ∧
    HasDerivAt (fun q => u q z)
      ((1/√(π*t))*y (projIcc a b s.strict.le z) + L ρ (L ρ (u t)) z) t ∧
    u t z = (∫ p : Ξ × Ω, killed X τ g (p.1,inverse (U p.2) t) ∂R.prod P) ∧
    u t z = (∫ p : Ξ × W, killed X τ g (p.1,|Y p.2|) ∂R.prod Q) := by
  obtain ⟨_,hb,hc,he⟩ := (s.expansion h).fourth H
  have hi := h.from_kernel H hk hx hτ ht
  refine ⟨s.initial h H,s.initial_field h H,hb,hc t ht,?_,hi,
    hi.trans (H.stopped_clocks hx hτ g.continuous.measurable
      (fun x => g.norm_coe_le_norm x) ht hm hy)⟩
  have hh := he t ht z hz
  rw [(s.expansion h).once H 0 hz,s.initial_field h H z] at hh
  exact hh

#print axioms fourth_payoff

end Spectrum
end Interval

end NonLocalLib.Application.H4.Fifth
