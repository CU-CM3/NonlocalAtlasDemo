module

public import NonLocalLib.Application.I6GradedOscillation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A simultaneous estimate for both components of the weighted energy
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open NonLocalLib.Kernel.Extension
variable {s m a b y : ℝ}
variable {Y : ℝ}


theorem segment_range {u v : ℝ} (hab : a < b) (hv : v ≤ u) (hy : y ∈ Icc a b) :
    segment a b u v y ∈ Icc v u := by
  have hn := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv) (sub_nonneg.mpr hab.le)
  constructor
  · calc
      v = segment a b u v b := (segment_right hab u v).symm
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonpos_right
        (show y-a ≤ b-a by linarith [hy.2]) hn) _
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy.1) hn)

theorem mass_gap (hs : s ∈ Ioo (0:ℝ) 1) (hm : 0 < m) (ha : 0 < a)
    (hab : a < b) (hb : b ≤ Y) (hy : y ∈ Icc a b) :
    m * |segment a b (value s m Y a) (value s m Y b) y - value s m Y y| ≤ bound s a := by
  have h0 := ha.le.trans (hab.le.trans hb)
  have a' : a ∈ Icc 0 Y := ⟨ha.le,hab.le.trans hb⟩
  have b' : b ∈ Icc 0 Y := ⟨ha.le.trans hab.le,hb⟩
  have y' := Icc_subset_Icc ha.le hb hy
  have hi := value_anti hs hm h0
  have hv := segment_range hab (hi a' b' hab.le) hy
  have h : |segment a b (value s m Y a) (value s m Y b) y - value s m Y y| ≤ value s m Y a :=
    abs_sub_le_iff.mpr ⟨(sub_le_self _ (value_nonneg hs hm y')).trans hv.2,
      (sub_le_self _ ((value_nonneg hs hm b').trans hv.1)).trans (hi a' y' hy.1)⟩
  apply ((mul_le_mul_of_nonneg_left h hm.le).trans
    (mass_le hs hm (show a ∈ Ioc 0 Y from ⟨ha,a'.2⟩))).trans
  exact mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (constant_pos hs).le))
    (Real.rpow_nonneg ha.le _)

theorem joint_gap (hs : s ∈ Ioo (0:ℝ) 1) (hm : 0 < m) (ha : 0 < a)
    (hab : a < b) (hb : b ≤ Y) (hy : y ∈ Icc a b) :
    m * (segment a b (value s m Y a) (value s m Y b) y - value s m Y y)^2 +
      ((value s m Y b - value s m Y a) / (b-a) - slope s m Y y)^2 ≤
        2 * (bound s a * (b-a))^2 := by
  let r := segment a b (value s m Y a) (value s m Y b) y - value s m Y y
  have h₁ : m*r^2 ≤ (bound s a * (b-a))^2 := by
    calc
      m*r^2 = m * |r| * |r| := by rw [mul_assoc,← sq,sq_abs]
      _ ≤ bound s a * (bound s a * (b-a) * (b-a)) :=
        mul_le_mul (mass_gap hs hm ha hab hb hy) (segment_gap hs hm ha hab hb hy)
          (abs_nonneg _) (bound_pos hs ha).le
      _ = _ := by ring
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) (slope_gap hs hm ha hab hb hy) 2
  rw [sq_abs] at h₂
  rw [two_mul]
  exact add_le_add h₁ h₂

end NonLocalLib.Application.I6.Graded
