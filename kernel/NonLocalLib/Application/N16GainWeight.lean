module

public import NonLocalLib.Application.N16GainDirection
public import NonLocalLib.Application.N16GainUpper
public import NonLocalLib.Application.C9DirichletIntegral
public import NonLocalLib.Application.C7InteriorLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N16 · Inhomogeneous Sobolev weights on frequency space
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Gain
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace ComplexConjugate FourierTransform

variable {s σ r a b c t R A B C : ℝ} {j k m N : ℕ}

open scoped SchwartzMap ContDiff

variable {n : ℕ}
local notation "X" => C9.Space n
variable {x y z v ξ ζ : C9.Space n}


def rad (x : X) := max 1 ‖x‖
def W (a : ℝ) (x : X) := rad x ^ a

theorem rad_one (x : X) : 1 ≤ rad x := le_max_left _ _
theorem rad_norm (x : X) : ‖x‖ ≤ rad x := le_max_right _ _
theorem rad_pos (x : X) : 0 < rad x := one_pos.trans_le (rad_one x)

theorem rad_near (x y : X) : rad x ≤ 2*rad (x-y) * rad y := by
  have h := rad_one (x-y)
  have h' := rad_one y
  have h₀ := mul_le_mul h h' zero_le_one (rad_pos _).le
  refine max_le (by linarith) ?_
  have hx := norm_sub_norm_le x y
  nlinarith only [hx,rad_norm y,rad_norm (x-y),
    le_mul_of_one_le_right (rad_pos (x-y)).le h',
    le_mul_of_one_le_left (rad_pos y).le h]

theorem rad_swap (x y : X) : rad (x-y) = rad (y-x) := by
  simp only [rad,norm_sub_rev x y]

theorem W_pos (a : ℝ) (x : X) : 0 < W a x := rpow_pos_of_pos (rad_pos _) _

theorem W_mono (hab : a ≤ b) (x : X) : W a x ≤ W b x :=
  rpow_le_rpow_of_exponent_le (rad_one _) hab

theorem W_add (a b : ℝ) (x : X) : W (a+b) x = W a x * W b x :=
  rpow_add (rad_pos _) a b

theorem W_sq (a : ℝ) (x : X) : W (2*a) x = W a x ^ 2 := by
  rw [two_mul,W_add,sq]

theorem W_meas (a : ℝ) : Measurable (W (n := n) a) := by unfold W rad; fun_prop

theorem W_ratio_pos (ha : 0 ≤ a) (hl : a ≤ 1) (x y : X) :
    W a x ≤ 2*rad (x-y) * W a y := by
  have h : 1 ≤ 2*rad (x-y) := by linarith only [rad_one (x-y)]
  unfold W
  refine (rpow_le_rpow (rad_pos _).le (rad_near x y) ha).trans ?_
  rw [mul_rpow (by linarith) (rad_pos y).le]
  exact mul_le_mul_of_nonneg_right (by simpa using rpow_le_rpow_of_exponent_le h hl)
    (rpow_nonneg (rad_pos _).le _)

theorem W_ratio (ha : -1 ≤ a) (hl : a ≤ 1) (x y : X) :
    W a x ≤ 2*rad (x-y) * W a y := by
  rcases le_total 0 a with h|h
  · exact W_ratio_pos h hl x y
  have he := W_ratio_pos (neg_nonneg.mpr h) (show -a ≤ 1 by linarith) y x
  rw [rad_swap y x] at he
  unfold W at *
  rw [rpow_neg (rad_pos y).le,rpow_neg (rad_pos x).le] at he
  have hx := rpow_pos_of_pos (rad_pos x) a
  have hy := rpow_pos_of_pos (rad_pos y) a
  field_simp at he
  linarith

end NonLocalLib.Application.N16.Gain
