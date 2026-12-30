module

public import NonLocalLib.Kernel.MatchLipschitz
public import NonLocalLib.Kernel.MatchPlanar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Almost sure sampling bounds at the sharp dimension-dependent scales

Combine the planar estimate with the hierarchical bound in higher
dimensions. The conclusion is a family of capacity inequalities for
overlapping balls at almost every realization of the sample.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ν μ : Measure E} [ν.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    {ρ : E → ℝ≥0∞} {D : Set E} {a b : ℝ}
    [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P] {Z : ℕ → X → E}

/-- Independent draws inside a bounded, connected open set with
Lipschitz boundary. In the plane the rate uses the exponent 3/4. -/
theorem Draws.sharp_sampling (hw : Draws P μ Z) (hd : 2 ≤ Module.finrank ℝ E)
    (ho : IsOpen D) (hc : IsConnected D) (hD : Bornology.IsBounded D)
    (hr : graphBoundary D (Module.finrank ℝ E)) (hf : ∀ᵐ x ∂μ, x ∈ D)
    (he : μ = ν.withDensity ρ) (ha : 0 < a) (hb : 0 < b)
    (hh : ∀ᵐ x ∂ν, x ∈ D → ENNReal.ofReal a ≤ ρ x ∧ ρ x ≤ ENNReal.ofReal b) :
    ∃ C > (0:ℝ), ∀ᵐ ω ∂P, ∀ᶠ n in atTop, enough μ
      (fun i : Fin n => Z i.val ω) (C * cloudRate (Module.finrank ℝ E) n) := by
  by_cases hd2 : Module.finrank ℝ E = 2
  · rw [hd2] at hr ⊢
    obtain ⟨t,e,ht,hcov,hLip⟩ := hr.finite_cover hd2 ho hc.nonempty hD
    obtain ⟨_,_,_,hs⟩ := charts_windows hd2 hcov hLip (density_control he hD ha hb hh) ha hb hf hD
    obtain ⟨M,hm,hM⟩ := (Metric.isBounded_iff_exists_ge 1).mp hD
    obtain ⟨p,hp,K,hK,⟨s⟩⟩ := hs.hierarchy hc.isPreconnected
      (zero_lt_one.trans_le hm) (fun _ h _ h' => hM h h')
    exact Plane.planar_sampling hs s hp hK hw
  exact hw.region_high (by omega) ho hc hD hr hf he ha hb hh

#print axioms Draws.sharp_sampling

end NonLocalLib.Kernel.MassAssignment
