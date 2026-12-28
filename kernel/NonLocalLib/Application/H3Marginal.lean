module

public import NonLocalLib.Application.H3MixtureExclusion
public import NonLocalLib.Application.H3FirstMoment

/-!
# H3 · The time-changed marginal is not operator stable

Work with the independent product realization in Theorem 4.2. The
clock is the actual infimum for strict first passage. No density,
symmetry, small-jump moment, or characteristic decay is assumed.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Projection

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Application.H3Fifth
open Kinetic Orbit ProbabilityTheory
open Clock IndependentLimits InverseClock RandomTime

variable {Ω W E : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {A : Ω → ℝ → E} {U : W → ℝ → ℝ} {β t : ℝ}

variable [FiniteDimensional ℝ E] [Nontrivial E]

-- claim: H3-t4-3@1
/-- Journal pp. 633–634, Theorem 4.3. At every positive deterministic
time the law of A(E(t)) is not operator stable, even with centering.
This uses only the full operator Lévy motion and the independent
positive strictly stable clock of Section 2. An inverse moment argument
retains the complex phase in (4.9) and avoids a density tail expansion. -/
theorem marginal (h : Motion P A) (c : Law Q U β)
    (hs : Separated Unit Q U) (ht : 0 < t) :
    ¬ OperatorStable ((P.prod Q).map (process A U t)) := by
  obtain ⟨V,hV,hVM,he⟩ := Dependence.modification c.valid c.eval
  let Y (w : W) := inverse (V w) t
  have hm : Measurable Y := inverse_measurable hV hVM t
  have hp : ∀ᵐ w ∂Q, 0 < Y w := Eventually.of_forall fun w => (hV w).inverse_pos ht
  have ha : process A U t =ᵐ[P.prod Q] observed A Y := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae he] with a ha
    change A a.1 (inverse (U a.2) t) = A a.1 (inverse (V a.2) t)
    rw [show U a.2 = V a.2 from ha]
  rw [Measure.map_congr ha]
  exact fun ho => inverse_diverges c hs ht hV hVM he (h.required hm hp ho)

#print axioms marginal

end NonLocalLib.Application.H3.Projection
