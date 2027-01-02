module

public import NonLocalLib.Kernel.Interaction
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Space-time integrability of a pair resultant

Interchanging the two material points preserves the entire space-time
measure. No uniform-in-time pointwise bound is required.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.Interaction

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

variable {S X E : Type*} [MeasurableSpace S] [MeasurableSpace X]
    {ν : Measure S} {μ : Measure X} [SFinite ν] [SFinite μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem pair_resultant {F : S → X → X → E}
    (hf : Integrable (fun p : S × X × X => F p.1 p.2.1 p.2.2) (ν.prod (μ.prod μ))) :
    Integrable (fun p : S × X => net μ (directed (F p.1)) p.2) (ν.prod μ) := by
  have hswap : Integrable (fun p : S × X × X => F p.1 p.2.2 p.2.1) (ν.prod (μ.prod μ)) :=
    ((MeasurePreserving.id ν).prod Measure.measurePreserving_swap).integrable_comp_of_integrable hf
  have hg := (measurePreserving_prodAssoc ν μ μ).integrable_comp_of_integrable (hf.sub hswap)
  exact hg.integral_prod_left

omit [SFinite ν] [NormedSpace ℝ E] in
/-- Sectionwise equality suffices when the second representative is
measurable on the product. -/
theorem integrable_slices_congr {f g : S × X → E} (hf : Integrable f (ν.prod μ))
    (hg : AEStronglyMeasurable g (ν.prod μ))
    (he : ∀ᵐ s ∂ν, (fun x => f (s,x)) =ᵐ[μ] fun x => g (s,x)) :
    Integrable g (ν.prod μ) := by
  obtain ⟨hs,hi⟩ := (integrable_prod_iff hf.aestronglyMeasurable).mp hf
  apply (integrable_prod_iff hg).mpr
  constructor
  · filter_upwards [he,hs] with s hx hi'
    exact hi'.congr hx
  · apply hi.congr
    filter_upwards [he] with s hx
    exact integral_congr_ae (hx.mono fun x h => congrArg norm h)

end NonLocalLib.Kernel.Interaction
