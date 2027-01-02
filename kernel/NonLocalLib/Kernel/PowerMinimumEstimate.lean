module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Convex.Topology
public import NonLocalLib.Kernel.PowerMinimumIntegral
public import NonLocalLib.Kernel.PowerMinimumPointwise
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The uniform midpoint estimate in real Lp
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.PowerMinimum

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {p x y ε C : ℝ}

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}

theorem deficit (μ : Measure Y) (hp : 1 < p) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : Values μ p, ‖u-v‖^p ≤
      ε*‖u‖^p + C*(‖u‖^p+‖v‖^p-2*‖center u v‖^p) := by
  obtain ⟨L,hL,h⟩ := pointwise hp he
  refine ⟨L,hL,fun u v => ?_⟩
  have hi := zero_lt_one.trans hp
  have hu := power_mem hi u
  have hv := power_mem hi v
  have hc := (power_mem hi (center u v)).const_mul 2
  have hadd : Integrable (fun t => ‖u t‖^p+‖v t‖^p) μ := hu.add hv
  have hq : Integrable (fun t => ‖u t‖^p+‖v t‖^p-2*‖center u v t‖^p) μ := hadd.sub hc
  rw [← power_eq hi (u-v),← power_eq hi u,← power_eq hi v,← power_eq hi (center u v),
    ← integral_const_mul (2:ℝ),← integral_add hu hv,← integral_sub hadd hc,
    ← integral_const_mul L,← integral_const_mul ε,← integral_add (hu.const_mul _) (hq.const_mul _)]
  apply integral_mono_ae (power_mem hi _) ((hu.const_mul _).add (hq.const_mul _))
  filter_upwards [Lp.coeFn_sub u v,center_ae u v] with t ht hc'
  simp only [ht,Pi.sub_apply,Pi.add_apply,Real.norm_eq_abs,hc']
  exact h _ _

end NonLocalLib.Kernel.PowerMinimum
