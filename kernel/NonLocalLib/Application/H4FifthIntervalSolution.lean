module

public import NonLocalLib.Application.H4FifthIntervalInput
public import NonLocalLib.Application.H4FifthHeatKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Classical interval fractional dynamics and the killed payoff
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

namespace Spectrum

variable (s : Spectrum a b ρ μ φ) (h : Input B φ μ g y)
include s h

-- claim: H4-t3-6@1
/-- On intervals with continuous positive diffusion, the actual
divergence equation, continuous boundary derivative, initial datum
and inverse-time payoff follow from the spatial modes and the
ordinary transition kernel. -/
theorem fractional_payoff (H : Stable P U β)
    (hz : z ∈ Ioo a b)
    (hk : Input.Kernel ν μ φ g R X τ (projIcc a b s.strict.le z))
    (hx : Measurable X) (hτ : Measurable τ) (ht : 0 < t) :
    let u := (s.expansion h).solution P U
    let v := (s.expansion h).applied P U
    let r := (s.expansion h).rate P U β
    (∀ w, u 0 w = g (projIcc a b s.strict.le w)) ∧
    (∀ q, u q a = 0 ∧ u q b = 0) ∧
    ClassicalOn a b ρ (u t) (v t) ∧
    HasDerivAt (fun q => u q z) (r t z) t ∧
    IntervalIntegrable (fun q => kernel β q • r (t-q) z) volume 0 t ∧
    conv (kernel β) (fun q => r q z) t = L ρ (u t) z ∧
    u t z = ∫ p : Ξ × Ω, killed X τ g (p.1,inverse (U p.2) t) ∂R.prod P := by
  obtain ⟨_,hb,hc,he⟩ := (s.expansion h).fractional H
  obtain ⟨hd,hi,hl⟩ := he t ht z hz
  exact ⟨s.initial h H,hb,hc t,hd,hi,hl,h.from_kernel H hk hx hτ ht⟩

#print axioms fractional_payoff

end Spectrum
end Interval

end NonLocalLib.Application.H4.Fifth
