module

public import NonLocalLib.Application.H3FifthOperatorForm

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Spatial frequencies of the inverse-time process have strict modulus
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

omit [LocallyCompactSpace E] [SecondCountableTopology E] in
theorem DualDilation.continuous_process (o : DualDilation P A χ) (h : Increments P A)
    (c : ClockLaw Q U g β) (t : ℝ) :
    Continuous (processFourier P Q A U χ t) := by
  have hm (v : V) : Continuous (wave (χ v)) := by
    have := o.spatial v
    unfold wave
    fun_prop
  have hv (x : E) : Continuous (fun v => wave (χ v) x) := by
    have := o.frequency x
    unfold wave
    fun_prop
  apply continuous_iff_continuousAt.mpr
  intro v
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun w =>
      ((hm w).measurable.comp (h.measurable_process c t)).aestronglyMeasurable)
    (Eventually.of_forall fun w => Eventually.of_forall fun a =>
      (wave_norm (χ w) (process A U t a)).le) (integrable_const _)
  exact Eventually.of_forall fun a => (hv (process A U t a)).tendsto v

omit [SecondCountableTopology E] in
theorem DualDilation.strict_process [SFinite μ] (o : DualDilation P A χ)
    (h : Increments P A) (d : Densities μ p) (hd : Marginals P A μ p)
    (c : ClockLaw Q U g β) (hg : Stable g β κ) (ht : 0 < t) (v : V) (hv : v ≠ 0) :
    ‖processFourier P Q A U χ t v‖ < 1 := by
  have hk := o.spatial v
  have hm : Continuous (wave (χ v)) := by unfold wave; fun_prop
  have ha : (P.prod Q).map (process A U t) ≪ μ := by
    rw [h.distribution d hd c hg ht]
    exact withDensity_absolutelyContinuous _ _
  have : IsProbabilityMeasure ((P.prod Q).map (process A U t)) :=
    (Measure.isProbabilityMeasure_map_iff (h.measurable_process c t).aemeasurable).mpr inferInstance
  rw [processFourier,← integral_map (h.measurable_process c t).aemeasurable
    hm.aestronglyMeasurable]
  exact strict_wave hk (o.nonzero v hv) ha

#print axioms DualDilation.strict_process

end Kinetic

end NonLocalLib.Application.H3Fifth
