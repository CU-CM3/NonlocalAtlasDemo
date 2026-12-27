module

public import NonLocalLib.Application.N16JacobiStart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paired reciprocal cutoffs on the two half-chords
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Jacobi
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped Real RealInnerProductSpace
open NonLocalLib.Kernel

variable {s t a b c d w p q x y z r R δ ε : ℝ} {i j k m n : ℕ}

def shift (c x : ℝ) := √(x^2+c^2)-c

theorem shift_pos (c : ℝ) (hx : 0 < x) : 0 < shift c x :=
  sub_pos.mpr (Real.lt_sqrt_of_sq_lt (by linarith [sq_pos_of_pos hx]))

theorem shift_mul (hx : 0 < x) (c : ℝ) : shift c x * shift (-c) x = x^2 := by
  have h := Real.sq_sqrt (show 0 ≤ x^2+c^2 by positivity)
  simp only [shift,neg_sq]
  linarith

theorem shift_quad (hx : 0 < x) (t c : ℝ) :
    quad t (t*c) (shift c x) = quad t 0 x := by
  have h : shift c x ^ 2 + 2*c*shift c x = x^2 := by
    rw [← shift_mul hx c]
    simp only [shift,neg_sq]
    ring
  unfold quad
  linarith only [congrArg (t * ·) h]

theorem shift_deriv (c : ℝ) (hx : 0 < x) : HasDerivAt (shift c) (x/√(x^2+c^2)) x := by
  have h := (((hasDerivAt_pow 2 x).add_const (c^2)).sqrt (by dsimp;positivity)).sub_const c
  convert h using 1
  · rfl
  norm_num
  field_simp

theorem shift_dist (c : ℝ) (hx : 0 < x) : |shift c x - x| ≤ 2*|c| := by
  have hh : x ≤ √(x^2+c^2) := by
    exact (Real.le_sqrt hx.le (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg c))
  have hu : √(x^2+c^2) ≤ x+|c| :=
    (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [sq_abs c,abs_nonneg c]⟩)
  unfold shift
  exact abs_le.mpr ⟨by linarith [le_abs_self c,abs_nonneg c],by linarith [neg_le_abs c]⟩

theorem shift_atTop (c : ℝ) : Tendsto (shift c) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro b
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (b+2*|c|)] with x hx hb
  linarith [(abs_le.mp (shift_dist c hx)).1]

end NonLocalLib.Application.N16.Jacobi
