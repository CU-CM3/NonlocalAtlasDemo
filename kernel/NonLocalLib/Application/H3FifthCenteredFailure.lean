module

public import NonLocalLib.Application.H3FifthCentered

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · The positive-time law cannot be embedded in a centered operator-stable process
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
open Real
namespace Kinetic
variable {g : ℝ → ℝ} {κ a y : ℝ} {z : ℂ}

open Function
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {A : Ω → ℝ → E} {k : E →+ ℝ} {μ : Measure E}
    {p : ℝ → E → ℝ}
open NonLocalLib.Kernel.InverseClock NonLocalLib.Kernel.RandomTime Orbit
variable {U : W → ℝ → ℝ}
variable {V : Type*} {χ : V → (E →+ ℝ)} {ψ : V → ℂ}
variable [NormedSpace ℝ E] [LocallyCompactSpace E] [μ.IsAddHaarMeasure] [μ.InnerRegular]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

variable {Z : Type*} [MeasurableSpace Z] {L : Measure Z} [IsProbabilityMeasure L]
    {B : Z → ℝ → E}

-- claim: H3-t4-3@1
/-- Journal pp. 633–634. A(E(t)) at positive time cannot have the
one-time law of any stationary independent-increment process whose
convolution powers are linear images up to translations, with the
associated dual action. This uses the actual independent product space.
Passage between definitions of operator stability is separate. -/
theorem DualDilation.excludes_centered [SFinite μ] [ProperSpace V] [Nontrivial V]
    (o : DualDilation P A χ) (h : Increments P A) (d : Densities μ p)
    (hd : Marginals P A μ p) (c : ClockLaw Q U g β) (hg : Stable g β κ) (ht : 0 < t)
    (hb : Increments L B) (hs : Centered L B χ) :
    (P.prod Q).map (process A U t) ≠ L.map (fun ω => B ω 1) := by
  intro he
  apply o.not_stable h d hd c hg ht
  have hv : processFourier P Q A U χ t = fun v => fourierTime L B (χ v) 1 := by
    funext v
    have hk := o.spatial v
    have hm : Continuous (wave (χ v)) := by unfold wave; fun_prop
    rw [processFourier,fourierTime,max_eq_left zero_le_one,
      ← integral_map (h.measurable_process c t).aemeasurable hm.aestronglyMeasurable,he,
      integral_map (hb.coordinates 1).aemeasurable hm.aestronglyMeasurable]
  rw [hv]
  exact hb.centered_modulus hs o.spatial

namespace DualDilation
#print axioms excludes_centered
end DualDilation

end Kinetic

end NonLocalLib.Application.H3Fifth
