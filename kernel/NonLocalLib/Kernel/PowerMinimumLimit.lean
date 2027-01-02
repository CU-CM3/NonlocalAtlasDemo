module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Convex.Topology
public import NonLocalLib.Kernel.PowerMinimumDensity
public import NonLocalLib.Kernel.PowerMinimumFatou
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Closed bounds for potential energies in the strong topology
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.PowerMinimum

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {p x y ε C : ℝ}

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable {F : Y → E → ℝ}


variable [Fact (1 ≤ ENNReal.ofReal p)]

theorem pass_value (hF : Density μ p F) (hp : 0 < p)
    {u : ℕ → Vector μ p E} {v : Vector μ p E} {b : ℕ → ℝ} {B : ℝ}
    (hu : Tendsto u atTop (𝓝 v)) (hb : Tendsto b atTop (𝓝 B))
    (he : ∀ i, value F (u i) ≤ b i) : value F v ≤ B := by
  obtain ⟨a,_,l,_,ha,_,hl,_,h⟩ := hF.growth
  have hg (w : Vector μ p E) : l ≤ᵐ[μ] fun x => F x (w x) := by
    filter_upwards [h] with x hx
    exact (le_add_of_nonneg_left (mul_nonneg ha.le
      (Real.rpow_nonneg (norm_nonneg _) _))).trans (hx (w x)).1
  obtain ⟨j,hj,ht⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  refine pass_upper hl (fun i => finite hF hp (u (j i))) (finite hF hp v)
    (fun i => hg _) (hg v) ?_ (hb.comp hj.tendsto_atTop) (fun i => he _)
  filter_upwards [ht,hF.convex] with x hx hc
  have hc' : Continuous (F x) := by
    simpa only [interior_univ,continuousOn_univ] using hc.continuousOn_interior
  exact (hc'.tendsto _).comp hx

end NonLocalLib.Kernel.PowerMinimum
