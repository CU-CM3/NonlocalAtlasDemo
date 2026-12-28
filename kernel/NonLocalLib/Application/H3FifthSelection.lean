module

public import NonLocalLib.Application.H3FifthShared

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Identification of the finite-dimensional distribution and continuity property
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
open NonLocalLib.Kernel.InverseClock Function
namespace Change
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {A : Ω → ℝ → E} {U : W → ℝ → ℝ}


open NonLocalLib.Application.H3 (clockVector vector_law)

-- claim: H3-t4-2@1
/-- Journal pp. 631–632. On the product law, formula (4.5) holds on
every measurable joint event, and the composition has no flat interval
at any spatial jump. Only coordinate measurability is needed for the
spatial process. The path-space convergence is separate. -/
theorem independent_selection (ha : ∀ ω, IsCadlag (A ω)) (hm : ∀ t, Measurable (fun ω => A ω t))
    (h₀ : ∀ᵐ ω ∂P, A ω 0 = 0) (hs : Stationary P A)
    (hp : ∀ w, Path (U w)) (hu : ∀ t ≥ 0, Measurable (fun w => U w t))
    (t : I → ℝ) {B : Set (I → E)} (hB : MeasurableSet B) :
    (P.prod Q) {p | (fun i => A p.1 (inverse (U p.2) (t i))) ∈ B} =
      (∫⁻ r, P {ω | (fun i => A ω (r i)) ∈ B} ∂Q.map (clockVector U t)) ∧
    (∀ᵐ p ∂P.prod Q, Compatible (A p.1) (U p.2)) :=
  ⟨vector_law P Q hp hu (joint ha hm) t hB,compatible ha hm h₀ hs hp hu⟩

#print axioms independent_selection

end Change

end NonLocalLib.Application.H3Fifth
