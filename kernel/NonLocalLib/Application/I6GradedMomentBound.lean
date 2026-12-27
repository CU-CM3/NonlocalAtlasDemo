module

public import NonLocalLib.Application.I6GradedMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform bounds for matching face moments
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open H7Continue
namespace Reference
variable {d : ℕ} {h C : ℝ}
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]


def momentFactor (d : ℕ) (C : ℝ) := 2*C^2 * (Region.pc d ^ 2 + Region.pc d)

theorem moment_nn (d : ℕ) (C : ℝ) : 0 ≤ momentFactor d C := by
  have := Region.pc_pos d
  unfold momentFactor
  positivity

theorem Moment.bound {K : Chart d h} {v : Plane d} (D : Moment K C v) (f : Field d) :
    (D.eval f - K.affine f v)^2 ≤ momentFactor d C * h^4 * K.mass f := by
  rw [D.error_avg,← sq_abs,← Real.norm_eq_abs]
  apply (K.R.avg_sq (D.local_cont f)).trans
  have hd : Continuous (fun x => ‖K.defect f x‖^2) := (K.defect_cont f).norm.pow 2
  have hg : Continuous (fun x => ‖K.delta f x‖^2) := (K.delta_cont f).norm.pow 2
  apply (K.R.avg_mono (g:=fun x => 2*C^2 * (‖K.defect f x‖^2 + h^2 * ‖K.delta f x‖^2))
    ((D.local_cont f).norm.pow 2)
    (continuous_const.mul (hd.add (continuous_const.mul hg))) (D.pointwise f)).trans
  rw [K.R.avg_mul,K.R.avg_add hd (g:=fun x => h^2 * ‖K.delta f x‖^2)
    (continuous_const.mul hg),K.R.avg_mul]
  apply (mul_le_mul_of_nonneg_left
    (add_le_add (K.affine_error f) (mul_le_mul_of_nonneg_left
      (K.gradient_error f) (sq_nonneg h))) (by positivity : 0 ≤ 2*C^2)).trans_eq
  unfold momentFactor
  ring

theorem sq_join (a b c : ℝ) : (a-b)^2 ≤ 2*((a-c)^2 + (b-c)^2) := by
  nlinarith only [sq_nonneg (a+b-2*c)]

theorem jump {K L : Chart d h} {v : Plane d} (D : Moment K C v) (E : Moment L C v)
    (f : Field d) (matchFace : D.eval f = E.eval f) :
    (K.affine f v - L.affine f v)^2 ≤
      2 * momentFactor d C * h^4 * (K.mass f + L.mass f) := by
  apply (sq_join _ _ (D.eval f)).trans
  rw [sub_sq_comm (K.affine f v),sub_sq_comm (L.affine f v)]
  have he := E.bound f
  rw [← matchFace] at he
  exact (mul_le_mul_of_nonneg_left (add_le_add (D.bound f) he) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring)

end Reference

end NonLocalLib.Application.I6.Graded
