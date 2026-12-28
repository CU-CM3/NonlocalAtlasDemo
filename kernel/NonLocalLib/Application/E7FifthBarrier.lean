module

public import NonLocalLib.Application.E7FifthPressure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Directional exponential barriers with a coercive floor

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 10–20.
A radial exponential is the infimum of the directional exponentials.
The quadratic floor makes it possible to take a maximum on a compact
set without presupposing decay of the unknown solution.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E7Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a A η d r t : ℝ} {x y e : E}

def barrier (a A η : ℝ) (e x : E) :=
  A * exp (-a*⟪e,x⟫) + η*(1+‖x‖^2)

def first (a A η : ℝ) (e x y : E) :=
  (A * exp (-a*⟪e,x⟫)) * (-a*⟪e,y⟫) + η*(2*⟪x,y⟫)

theorem projection (he : ‖e‖ ≤ 1) (y : E) : |⟪e,y⟫| ≤ ‖y‖ :=
  (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) he)

theorem initial (ha : 0 < a) (hA : 0 < A) (hη : 0 < η) (he : ‖e‖ ≤ 1) (x : E) :
    A * exp (-a*‖x‖) ≤ barrier a A η e x := by
  apply le_add_of_le_of_nonneg _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ hA.le
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    ((le_abs_self _).trans (projection he x)) (neg_nonpos.mpr ha.le))

theorem barrier_floor (hA : 0 < A) (hη : 0 < η) (a : ℝ) (e x : E) :
    η ≤ barrier a A η e x := by
  exact le_add_of_nonneg_of_le (by positivity)
    (le_mul_of_one_le_right hη.le (le_add_of_nonneg_right (sq_nonneg _)))

theorem barrier_continuous (a A η : ℝ) (e : E) :
    Continuous (barrier a A η e) := by
  unfold barrier
  fun_prop

theorem first_smul (a A η : ℝ) (e x y : E) (t : ℝ) :
    first a A η e x (t • y) = t * first a A η e x y := by
  unfold first
  rw [real_inner_smul_right,real_inner_smul_right]
  ring

theorem first_neg (a A η : ℝ) (e x y : E) :
    first a A η e x (-y) = -first a A η e x y := by
  unfold first
  rw [inner_neg_right,inner_neg_right]
  ring

theorem first_bound (ha : 0 < a) (hA : 0 < A) (hη : 0 < η)
    (he : ‖e‖ ≤ 1) (hd : 1 ≤ d) (ha' : a ≤ d) (x y : E) :
    |first a A η e x y| ≤ d * barrier a A η e x * ‖y‖ := by
  have ht : |2 * ⟪x,y⟫| ≤ (1+‖x‖^2) * ‖y‖ := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [abs_real_inner_le_norm x y,
      mul_nonneg (sq_nonneg (‖x‖-1)) (norm_nonneg y)]
  have hp : |(-a)*⟪e,y⟫| ≤ d * ‖y‖ := by
    rw [abs_mul,abs_neg,abs_of_pos ha]
    exact mul_le_mul ha' (projection he y) (abs_nonneg _) (ha.trans_le ha').le
  unfold first barrier
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (by positivity : 0 < A * exp _),abs_mul η,abs_of_pos hη]
  linarith only [mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ A*exp (-a*⟪e,x⟫)),
    mul_le_mul_of_nonneg_left ht hη.le,
    mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ η*(1+‖x‖^2)*‖y‖)]

theorem barrier_step (ha : 0 < a) (hA : 0 < A) (hη : 0 < η)
    (he : ‖e‖ ≤ 1) (hd : 1 ≤ d) (ha' : a^2 ≤ d) (hr : a*r ≤ 1)
    (x : E) (hy : ‖y‖ ≤ r) :
    barrier a A η e (x+y) - barrier a A η e x ≤
      first a A η e x y + d * barrier a A η e x * ‖y‖^2 := by
  let z := -a*⟪e,y⟫
  have hz : |z| ≤ a*‖y‖ := by
    rw [show z = -a*⟪e,y⟫ from rfl,abs_mul,abs_neg,abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left (projection he y) ha.le
  have h₁ : exp z - 1 - z ≤ d*‖y‖^2 := by
    apply (le_abs_self _).trans
    apply (Real.abs_exp_sub_one_sub_id_le (hz.trans
      ((mul_le_mul_of_nonneg_left hy ha.le).trans hr))).trans
    have h₂ : z^2 ≤ (a*‖y‖)^2 := sq_le_sq.mpr (by rwa [abs_of_nonneg (by positivity :
        0 ≤ a*‖y‖)])
    rw [mul_pow a ‖y‖] at h₂
    exact h₂.trans (mul_le_mul_of_nonneg_right ha' (sq_nonneg _))
  have h₃ : 1 ≤ d*(1+‖x‖^2) :=
    one_le_mul_of_one_le_of_one_le hd (le_add_of_nonneg_right (sq_nonneg _))
  unfold barrier first
  rw [inner_add_right,mul_add,exp_add,norm_add_sq_real]
  unfold z at h₁
  linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ A*exp (-a*⟪e,x⟫)),
    mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ η*‖y‖^2)]

#print axioms barrier_step

end NonLocalLib.Application.E7Fifth
