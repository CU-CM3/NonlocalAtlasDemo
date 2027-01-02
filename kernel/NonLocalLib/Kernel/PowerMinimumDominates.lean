module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Power growth dominates any affine load
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.PowerMinimum

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical


theorem dominates {p a b : ℝ} (hp : 1 < p) (ha : 0 < a) (hb : 0 ≤ b) :
    ∃ K : ℝ, ∀ x : ℝ, 0 ≤ x → b*x ≤ a*x^p + K := by
  obtain ⟨R,hR⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop (sub_pos.mpr hp)).eventually (eventually_ge_atTop (b/a)))
  refine ⟨b*|R|,fun x hx => ?_⟩
  by_cases h : x ≤ |R|
  · exact (mul_le_mul_of_nonneg_left h hb).trans (le_add_of_nonneg_left (by positivity))
  have hx' := lt_of_le_of_lt (abs_nonneg _) (lt_of_not_ge h)
  have hh := (div_le_iff₀' ha).mp (hR x ((le_abs_self R).trans (le_of_not_ge h)))
  have hpow : x^(p-1)*x = x^p := by rw [← Real.rpow_add_one hx'.ne',sub_add_cancel]
  refine le_trans (mul_le_mul_of_nonneg_right hh hx) ?_
  rw [mul_assoc,hpow]
  exact le_add_of_nonneg_right (by positivity)

end NonLocalLib.Kernel.PowerMinimum
