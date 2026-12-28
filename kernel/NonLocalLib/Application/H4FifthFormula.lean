module

public import NonLocalLib.Application.H4FifthDensityChange
public import NonLocalLib.Application.H4FifthPath
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# All four representations in (3.20)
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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ → E →L[ℝ] E} {x y : E} {u v : ℝ → E}
open NonLocalLib.Kernel.RandomTime
variable {Ξ S : Type*} [MeasurableSpace Ξ] [MeasurableSpace S]
  {R : Measure Ξ} [IsProbabilityMeasure R] {X : Ξ × ℝ → S}
  {τ : Ξ → ℝ} {f : S → ℝ} {C : ℝ} {e : E →L[ℝ] ℝ}


open NonLocalLib.Kernel.RandomTime

-- claim: H4-t3-6@1
/-- The four expressions in (3.20), including survival of the
time-changed process and both ordinary stable density integrals. -/
theorem representations (H : Stable P U β)
    {g : ℝ → ℝ≥0} (hg : Measurable g)
    (hd : P.map (fun ω => U ω 1) = (volume.restrict (Ioi 0)).withDensity
      (fun r => (g r : ℝ≥0∞)))
    (hx : Measurable X) (hτ : Measurable τ) (hf : Measurable f) (hb : ∀ z, |f z| ≤ C)
    {D : Set S} (he : ∀ᵐ w ∂R, ∀ s ≥ 0, s < τ w ↔ alive D (fun r => X (w,r)) s)
    (ht : 0 < t) :
    let u := ∫ p : Ξ × Ω, killed X τ f (p.1,inverse (U p.2) t) ∂R.prod P
    u = (∫ p : Ξ × Ω, Set.indicator
        {p : Ξ × Ω | alive D (fun r => X (p.1,inverse (U p.2) r)) t}
        (fun p => f (X (p.1,inverse (U p.2) t))) p ∂R.prod P) ∧
    u = (t/β) * (∫ s in Ioi 0, heat R X τ f s * (g (t*s^(-1/β)) : ℝ) * s^(-1/β-1)) ∧
    u = (∫ r in Ioi 0, heat R X τ f ((t/r)^β) * (g r : ℝ)) := by
  have hi := density_formula (R:=R) H hg hd hx hτ hf hb ht
  exact ⟨stopped_path H R D X τ f he ht.le,
    hi.trans (Density.change ht H.order.1 (heat R X τ f) (fun r => g r)),hi⟩

#print axioms representations

end NonLocalLib.Application.H4.Fifth
