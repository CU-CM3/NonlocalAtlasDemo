module

public import NonLocalLib.Application.F5PlaneScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Centered differences on dyadic rays
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Planar
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {H : Type*} [NormedAddCommGroup H]
    {s α b r t R C A : ℝ} {x y z h v : H} {f g : H → ℝ}

theorem double_second (hf : ∀ u w, diff w (diff w (diff w (diff w f))) u = 0)
    (x h : H) : second f x (h+h) = 4*second f x h := by
  have u := hf (x-(h+h)) h
  simp only [diff,show x-(h+h)+h=x-h by abel,sub_add_cancel] at u
  unfold second
  rw [← add_assoc x h h]
  linarith

variable [InnerProductSpace ℝ H]

theorem binary (hf : ∀ u w, diff w (diff w (diff w (diff w f))) u = 0)
    (x h : H) (n : ℕ) :
    second f x ((2:ℝ)^n • h) = ((2:ℝ)^n)^2 * second f x h := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_smul,two_smul,double_second hf,ih]
    ring

theorem AtScale.stretched (bound : AtScale (1+α) C f) (hc : 0 < C)
    (ha' : α ≤ 1) (hR : 1 ≤ R) (hx : ‖x‖ ≤ R) (z : H) :
    |second f x (R • z)| ≤ (10*C*gauge α z)*R^(1+α) := by
  have hr : 0 < R := zero_lt_one.trans_le hR
  have u := bound.recenter hc ha' le_rfl hR hx z
  have w := bound.recenter hc ha' le_rfl hR hx (-z)
  rw [gauge_neg,smul_neg,← sub_eq_add_neg] at w
  have v := (bound _ hR _ hx).trans
    (le_mul_of_one_le_right (by positivity) (gauge_one α z))
  unfold second
  rw [abs_le] at *
  constructor <;> linarith

end NonLocalLib.Application.F5.Planar
