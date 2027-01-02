module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Convex.Topology
public import NonLocalLib.Kernel.PowerMinimumDensity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Convexity of the potential on vector-valued Lp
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


theorem convex_value (hF : Density μ p F) (hp : 0 < p) :
    ConvexOn ℝ univ (fun u : Vector μ p E => value F u) := by
  refine ⟨convex_univ,?_⟩
  intro u _ v _ a b ha hb h
  simp only [smul_eq_mul,value]
  rw [← integral_const_mul,← integral_const_mul b,← integral_add
    ((finite hF hp u).const_mul _) ((finite hF hp v).const_mul _)]
  apply integral_mono_ae (finite hF hp _)
    (((finite hF hp u).const_mul _).add ((finite hF hp v).const_mul _))
  filter_upwards [hF.convex,Lp.coeFn_add (a • u) (b • v),Lp.coeFn_smul a u,
    Lp.coeFn_smul b v] with x hc he h₁ h₂
  simp only [he,Pi.add_apply,h₁,h₂,Pi.smul_apply]
  exact hc.2 (mem_univ (u x)) (mem_univ (v x)) ha hb h

end NonLocalLib.Kernel.PowerMinimum
