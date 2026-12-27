module

public import NonLocalLib.Application.I6GradedComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Energy contribution of any layer away from zero
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open NonLocalLib.Kernel.Extension
variable {s m a b y : ℝ}
variable {Y : ℝ}


variable {R : ℝ}

theorem weight_side (hs : 0 < s) (ha : 0 < a) (hay : a ≤ y) (hr : y ≤ R*a) :
    y^(1-2*s) ≤ R * a^(1-2*s) := by
  have hy := ha.trans_le hay
  rw [Real.rpow_sub hy,Real.rpow_one,Real.rpow_sub ha,Real.rpow_one,← mul_div_assoc]
  exact div_le_div₀ (hy.le.trans hr) hr (Real.rpow_pos_of_pos ha _)
    (Real.rpow_le_rpow ha.le hay (by positivity))

def cellFactor (s R : ℝ) := 2 * R * verticalConstant s ^ 2

theorem loss_bound (hs : s ∈ Ioo (0:ℝ) 1) (hm : 0 < m) (ha : 0 < a)
    (hab : a < b) (hb : b ≤ Y) (hr : b ≤ R*a) (hy : y ∈ Icc a b) :
    loss s m Y a b (value s m Y a) (value s m Y b) y ≤
      cellFactor s R * (b-a)^2 * a^(2*s-3) := by
  have h : a^(1-2*s) * (a^(2*s-2))^2 = a^(2*s-3) := by
    rw [sq,← Real.rpow_add ha,← Real.rpow_add ha]
    congr 1
    ring
  have hr' := weight_side hs.1 ha hy.1 (hy.2.trans hr)
  have hn := Real.rpow_nonneg (ha.le.trans hy.1) (1-2*s)
  apply (mul_le_mul hr' (joint_gap hs hm ha hab hb hy)
    (add_nonneg (mul_nonneg hm.le (sq_nonneg _)) (sq_nonneg _)) (hn.trans hr')).trans_eq
  unfold cellFactor bound
  rw [← h]
  ring

theorem positive_cell (hs : s ∈ Ioo (0:ℝ) 1) (hm : 0 < m) (ha : 0 < a)
    (hab : a < b) (hb : b ≤ Y) (hr : b ≤ R*a) :
    work s m a b (value s m Y a) (value s m Y b) ≤
      value s m Y a * current s m Y a - value s m Y b * current s m Y b +
        cellFactor s R * (b-a)^3 * a^(2*s-3) := by
  apply (compare_work hs hm ha hab hb
    (fun x hx => loss_bound hs hm ha hab hb hr (Ioo_subset_Icc_self hx))).trans_eq
  ring

end NonLocalLib.Application.I6.Graded
