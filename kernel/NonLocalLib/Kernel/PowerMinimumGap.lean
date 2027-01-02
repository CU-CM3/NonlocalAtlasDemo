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
# Strict midpoint deficit of an absolute power
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.PowerMinimum

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {p x y ε C : ℝ}

def gap (p x y : ℝ) := |x|^p + |y|^p - 2* |(x+y)/2|^p

theorem gap_pos (hp : 1 < p) (hxy : x ≠ y) : 0 < gap p x y := by
  have hp' := zero_lt_one.trans hp
  by_cases h : |x| = |y|
  · have he := (abs_eq_abs.mp h).resolve_left hxy
    have hx : 0 < |x| := abs_pos.mpr fun h => hxy (by linarith)
    rw [gap,← h,show x+y = 0 by linarith,zero_div,abs_zero,Real.zero_rpow hp'.ne']
    linarith only [Real.rpow_pos_of_pos hx p]
  have hs := (strictConvexOn_rpow hp).2
    (show |x| ∈ Ici (0:ℝ) from abs_nonneg x) (show |y| ∈ Ici (0:ℝ) from abs_nonneg y)
    h (show 0 < (1/2:ℝ) by norm_num) (show 0 < (1/2:ℝ) by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hs
  have hl : |(x+y)/2|^p ≤ ((1/2:ℝ)* |x| + 1/2* |y|)^p := by
    apply Real.rpow_le_rpow (abs_nonneg _) _ hp'.le
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [abs_add_le x y]
  unfold gap
  linarith only [hl,hs]

theorem gap_nonneg (hp : 1 < p) (x y : ℝ) : 0 ≤ gap p x y := by
  by_cases he : x = y
  · rw [he,gap,show (y+y)/2 = y by ring]
    linarith
  exact (gap_pos hp he).le

theorem continuous_gap (hp : 1 < p) : Continuous (fun x => gap p x (x-1)) := by
  have hp' := (zero_lt_one.trans hp).le
  unfold gap
  fun_prop

end NonLocalLib.Kernel.PowerMinimum
