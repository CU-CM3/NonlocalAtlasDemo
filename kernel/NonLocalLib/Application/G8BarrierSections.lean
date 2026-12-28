module

public import NonLocalLib.Application.G8BarrierConcentration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transfer a uniform probability bound from deterministic to independent random centers
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Barrier
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open Voids ProbabilityTheory
variable {X E : Type*} [MeasurableSpace X] [MeasurableSpace E]
    {P : Measure X} {μ : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    {Z : ℕ → X → E} {n : ℕ} {S : Set E} {t b : ℝ}

theorem by_sections {Y : Type*} [MeasurableSpace Y]
    {U : X → E} {V : X → Y} (hu : Measurable U) (hv : Measurable V)
    (hi : IndepFun U V P) {B : Set (E × Y)} (hb : MeasurableSet B)
    (ht : 0 ≤ t) (h : ∀ x : E, P.real {ω | (x,V ω) ∈ B} ≤ t) :
    P.real {ω | (U ω,V ω) ∈ B} ≤ t := by
  have hs (x : E) : (P.map V) (Prod.mk x ⁻¹' B) ≤ ENNReal.ofReal t := by
    rw [Measure.map_apply hv (measurable_prodMk_left hb)]
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) ht).mpr (h x)
  have hp : IsProbabilityMeasure (P.map U) := ⟨by rw [Measure.map_apply hu MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have hm : P {ω | (U ω,V ω) ∈ B} ≤ ENNReal.ofReal t := by
    change P ((fun ω => (U ω,V ω)) ⁻¹' B) ≤ _
    rw [← Measure.map_apply (hu.prodMk hv) hb,
      hi.map_prod_eq_prod_map_map hu.aemeasurable hv.aemeasurable,Measure.prod_apply hb]
    apply le_trans (lintegral_mono hs)
    simp
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) ht).mp hm

def others (Z : ℕ → X → E) (n : ℕ) (ω : X) (i : ↥(Finset.range n)) :=
  Z i.val ω

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
theorem others_meas (h : Sample P μ Z) (n : ℕ) : Measurable (others Z n) :=
  Measurable.of_eval (fun i => (h.laws i.val).measurable)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
theorem independent_last (h : Sample P μ Z) (n : ℕ) :
    IndepFun (Z n) (others Z n) P := by
  have hi := h.independent.indepFun_finset {n} (Finset.range n) (by simp)
    (fun i => (h.laws i).measurable)
  exact hi.comp (measurable_pi_apply (⟨n,by simp⟩ : ↥({n} : Finset ℕ))) measurable_id

end NonLocalLib.Application.G8.Barrier
