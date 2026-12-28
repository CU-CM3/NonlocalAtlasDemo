module

public import NonLocalLib.Application.H4FifthFormula
public import NonLocalLib.Application.H4FifthBrownianDensity
public import NonLocalLib.Application.H4FifthSpectralKilled
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Both Brownian and both inverse-clock representations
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


open ProbabilityTheory Real NonLocalLib.Kernel.RandomTime
variable {W : Type*} [MeasurableSpace W] {Q : Measure W} [IsProbabilityMeasure Q] {Y : W → ℝ}

-- claim: H4-t4-4@1
/-- All four expressions following (4.14), including the density
integral and survival of the process run on inverse time. -/
theorem brownian_representations (H : Stable P U (1/2))
    (hx : Measurable X) (hτ : Measurable τ) (hf : Measurable f) (hb : ∀ z, |f z| ≤ C)
    {D : Set S} (he : ∀ᵐ w ∂R, ∀ s ≥ 0, s < τ w ↔ alive D (fun r => X (w,r)) s)
    (ht : 0 < t) (hm : Measurable Y) (hy : Q.map Y = gaussianReal 0 (2*t).toNNReal) :
    let u := ∫ p : Ξ × Ω, killed X τ f (p.1,inverse (U p.2) t) ∂R.prod P
    u = (∫ p : Ξ × W, killed X τ f (p.1,|Y p.2|) ∂R.prod Q) ∧
    u = (∫ p : Ξ × Ω, Set.indicator
        {p : Ξ × Ω | alive D (fun r => X (p.1,inverse (U p.2) r)) t}
        (fun p => f (X (p.1,inverse (U p.2) t))) p ∂R.prod P) ∧
    u = 2 * (∫ s in Ioi 0, heat R X τ f s * (exp (-(s^2)/(4*t)) / (2*√(π*t)))) := by
  refine ⟨H.stopped_clocks hx hτ hf hb ht hm hy,stopped_path H R D X τ f he ht.le,?_⟩
  rw [brownian_integral H hx hτ hf hb ht,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  dsimp only
  ring

#print axioms brownian_representations

end NonLocalLib.Application.H4.Fifth
