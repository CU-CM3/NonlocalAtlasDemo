module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Convex.Topology
public import NonLocalLib.Kernel.PowerMinimumQuotient
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Differentiating along a line with an integrable two-chord majorant
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.PowerMinimum

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {p x y ε C : ℝ}

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
variable {F : Y → E → ℝ}

variable {B : Y → E → E →L[ℝ] ℝ}


theorem variation (hF : Density μ p F) (hp : 0 < p)
    (hB : ∀ᵐ x ∂μ, ∀ z, HasFDerivAt (F x) (B x z) z) (u v : Vector μ p E) :
    Integrable (fun x => B x (u x) (v x)) μ ∧
    Tendsto (fun i => (step i)⁻¹ * (value F (u + step i • v) - value F u)) atTop
      (𝓝 (∫ x, B x (u x) (v x) ∂μ)) := by
  obtain ⟨hi,h⟩ := control_quotients hF hp u v
  have he : ∀ᵐ x ∂μ, ∀ i, (u + step i • v) x = u x + step i • v x := by
    refine ae_all_iff.mpr fun i => ?_
    filter_upwards [Lp.coeFn_add u (step i • v),Lp.coeFn_smul (step i) v] with x hx hy
    rw [hx,Pi.add_apply,hy,Pi.smul_apply]
  have ht : ∀ᵐ x ∂μ, Tendsto (fun i => quotient F u v i x) atTop
      (𝓝 (B x (u x) (v x))) := by
    filter_upwards [he,hB] with x hx hb
    simp only [quotient,hx]
    exact along (hb (u x)) (v x)
  have hm := fun i => (h i).1.aestronglyMeasurable
  have hb := fun i => (h i).2.1
  constructor
  · refine hi.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm ht) ?_
    filter_upwards [ht,ae_all_iff.mpr hb] with x hx hy
    exact le_of_tendsto_of_tendsto' hx.norm tendsto_const_nhds hy
  · exact (tendsto_integral_of_dominated_convergence _ hm hi hb ht).congr'
      (.of_forall fun i => (h i).2.2)

end NonLocalLib.Kernel.PowerMinimum
