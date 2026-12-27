module

public import NonLocalLib.Application.I6GradedObstacle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A frequency split absorbing the unknown control norm
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open NonLocalLib.Kernel.Extension
variable {s m a b y : ℝ}
variable {Y : ℝ}


def cutoffSize (s D : ℝ) := (8*D)^((s*4)⁻¹)

theorem level_large {D : ℝ} (hs : 0 < s) (hD : 0 < D) (h : cutoffSize s D ≤ m) :
    8*D ≤ (m^s)^4 := by
  have hn : 0 < 8*D := by positivity
  have hp : 0 < cutoffSize s D := Real.rpow_pos_of_pos hn _
  have le := Real.rpow_le_rpow hp.le h (by positivity : 0 ≤ s*4)
  rw [cutoffSize,Real.rpow_inv_rpow hn.le (by positivity),
    show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_mul_natCast (hp.le.trans h)] at le
  exact le

def lowPrice (s c D : ℝ) := 4*D * cutoffSize s D * (1/(c^2)^s)^4

variable {c M D v : ℝ}

theorem small_mode (hs : 0 < s) (hc : 0 < c) (h : c^2 ≤ m) (hv : v ≤ 1/m^s) :
    v ≤ 1/(c^2)^s :=
  hv.trans (one_div_le_one_div_of_le (Real.rpow_pos_of_pos (sq_pos_of_pos hc) _)
    (Real.rpow_le_rpow (sq_nonneg _) h hs.le))

theorem absorb (hs : 0 < s) (hc : 0 < c) (h : c^2 ≤ m)
    (hD : 0 < D) (hm : 0 ≤ M) (hn : 0 ≤ v) (hv : v ≤ 1/m^s) :
    4*D * min m M * v^4 ≤ (min m M)/2 + lowPrice s c D := by
  have hp := (sq_pos_of_pos hc).trans_le h
  have ht : 0 ≤ min m M := le_min hp.le hm
  have hu : 0 < cutoffSize s D := by unfold cutoffSize; positivity
  rcases le_total m (cutoffSize s D) with hl|hl
  · apply le_add_of_nonneg_of_le (by positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_left ((min_le_left m M).trans hl) (by positivity))
      (pow_le_pow_left₀ hn (small_mode hs hc h hv) 4) (by positivity) (by positivity)
  apply le_add_of_le_of_nonneg _ (by unfold lowPrice; positivity)
  have he : 4*D * v^4 ≤ 1/2 := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hv 4) (by positivity : 0 ≤ 4*D)).trans
    have h₁ := level_large hs hD hl
    rw [div_pow,one_pow,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [h₁]
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right he ht).trans_eq (by ring)

theorem smooth_mode (hs : 0 < s) (hc : 0 < c) (h : c^2 ≤ m)
    (hn : 0 ≤ v) (hv : v ≤ 1/m^s) :
    min m M * v^2 ≤ m^(1-s) * (1/(c^2)^s) ∧
      min m M * v^4 ≤ m^(1-s) * (1/(c^2)^s)^3 := by
  have hp := (sq_pos_of_pos hc).trans_le h
  have hw := small_mode hs hc h hv
  have h₁ : min m M * v ≤ m^(1-s) := by
    rw [Real.rpow_sub hp,Real.rpow_one]
    exact (mul_le_mul (min_le_left m M) hv hn hp.le).trans_eq (by ring)
  constructor
  · rw [sq,← mul_assoc]
    exact mul_le_mul h₁ hw hn (Real.rpow_nonneg hp.le _)
  rw [show min m M * v^4 = (min m M * v)*v^3 by ring]
  exact mul_le_mul h₁ (pow_le_pow_left₀ hn hw 3) (by positivity) (Real.rpow_nonneg hp.le _)

end NonLocalLib.Application.I6.Graded
