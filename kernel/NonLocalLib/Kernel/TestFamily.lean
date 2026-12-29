module
public import NonLocalLib.Kernel.BoundedPass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A dominated family of sectional test identities extends through bounded pointwise limits
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D A B : Set E} {u v : E → ℝ}
variable {L K : (E → ℝ) → ℝ}

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} {G : Z → ℝ}
  {R : Z → (E → ℝ) → ℝ}

/-- No joint measurability of a choice of densities is imposed.
Integrated smooth tests supply the starting measurable functions. -/
theorem Passes.family (hL : Passes D L) (hR : ∀ᵐ z ∂ν, Passes D (R z))
    (hG : Integrable G ν)
    (hb : ∀ v, Interior D v → ∀ᵐ z ∂ν, ‖R z v‖ ≤ G z)
    (he : ∀ v : E → ℝ, ContDiff ℝ 1 v → HasCompactSupport v → tsupport v ⊆ D →
      (∀ x, v x ∈ Icc 0 1) →
      Integrable (fun z => R z v) ν ∧ L v = ∫ z, R z v ∂ν)
    (hu : Interior D u) :
    Integrable (fun z => R z u) ν ∧ L u = ∫ z, R z u ∂ν := by
  induction hu with
  | test u hd hc hs ht => exact he u hd hc hs ht
  | limit u v hv ht ih =>
    have hm (n) : AEStronglyMeasurable (fun z => R z (v n)) ν := (ih n).1.1
    have hl : ∀ᵐ z ∂ν, Tendsto (fun n => R z (v n)) atTop (𝓝 (R z u)) :=
      hR.mono fun _ h => h u v hv ht
    refine ⟨hG.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm hl)
      (hb u (.limit u v hv ht)),?_⟩
    exact tendsto_nhds_unique
      ((hL u v hv ht).congr' (Eventually.of_forall fun n => (ih n).2))
      (tendsto_integral_of_dominated_convergence G hm hG (fun n => hb _ (hv n)) hl)

#print axioms Passes.family

end NonLocalLib.Kernel.Slicing
