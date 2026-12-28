module

public import NonLocalLib.Application.H4FifthRampTransform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# A one-sided Laplace test for the stable and Gaussian clock laws
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : Ω → ℝ} {Y : Ω' → ℝ} {a t : ℝ}


theorem Law.less (hm : Measurable X) (hn : Measurable Y)
    (hp : ∀ᵐ ω ∂P, 0 ≤ X ω) (hq : ∀ᵐ ω ∂Q, 0 ≤ Y ω)
    (he : ∀ a > 0, (∫ ω, Real.exp (-a*X ω) ∂P) = ∫ ω, Real.exp (-a*Y ω) ∂Q)
    (ht : 0 < t) : P {ω | X ω < t} = Q {ω | Y ω < t} := by
  have hw (n : ℕ) : Law.window P X n t = Law.window Q Y n t := by
    have h₁ := Law.smooth P hm n
    have h₂ := Law.smooth Q hn n
    apply H6Laplace.unique h₁.good h₂.good h₁.cont h₂.cont _ ht
    intro a ha
    rw [Law.transform hm hp n ha,Law.transform hn hq n ha,he a ha]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  exact tendsto_nhds_unique ((Law.limit (P:=P) hm t).congr hw) (Law.limit hn t)

#print axioms Law.less

end NonLocalLib.Application.H4.Fifth
