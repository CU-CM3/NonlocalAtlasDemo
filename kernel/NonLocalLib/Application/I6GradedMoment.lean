module

public import NonLocalLib.Application.I6GradedAffine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local volume formulas for nodal moments on a face

A dual face moment can be expressed by integration by parts as a volume integral of a value and gradient. Its defining data are the scaled coefficient bounds and affine reproduction. No bound on the interpolation error is part of these data.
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


structure Moment (K : Chart d h) (C : ℝ) (v : Plane d) where
  a : Plane d → ℝ
  b : Plane d → Plane d
  ca : Continuous a
  cb : Continuous b
  ba : ∀ x ∈ K.R.cell, ‖a x‖ ≤ C
  bb : ∀ x ∈ K.R.cell, ‖b x‖ ≤ C*h
  affine : ∀ (r : ℝ) (g : Plane d),
    K.R.avg (fun x => a x * (r + ⟪g,K.loc x⟫) + ⟪b x,g⟫) = r + ⟪g,v⟫

namespace Moment

variable {K : Chart d h} {v : Plane d} (D : Moment K C v) (f : Field d)

def eval := K.R.avg (fun x => D.a x * K.u f x + ⟪D.b x,K.grad f x⟫)

def localError (x : Plane d) := D.a x * K.defect f x + ⟪D.b x,K.delta f x⟫

theorem local_cont : Continuous (D.localError f) :=
  (D.ca.mul (K.defect_cont f)).add (D.cb.inner (K.delta_cont f))

theorem error_avg : D.eval f - K.affine f v = K.R.avg (D.localError f) := by
  have hc := (D.ca.mul (K.cont_u f)).add (D.cb.inner (K.cont_g f))
  have hd : Continuous (fun x => D.a x * K.affine f (K.loc x) + ⟪D.b x,K.slope f⟫) :=
    (D.ca.mul (continuous_const.add (continuous_const.inner K.cont))).add
      (D.cb.inner continuous_const)
  have he : K.affine f v =
      K.R.avg (fun x => D.a x * K.affine f (K.loc x) + ⟪D.b x,K.slope f⟫) :=
    (D.affine (K.constant f) (K.slope f)).symm
  rw [eval,he,← K.R.avg_sub
    (f:=fun x => D.a x * K.u f x + ⟪D.b x,K.grad f x⟫) hc hd]
  congr 1
  funext x
  unfold localError Chart.defect Chart.delta
  rw [inner_sub_right]
  ring

theorem pointwise (x : Plane d) (hx : x ∈ K.R.cell) :
    ‖D.localError f x‖^2 ≤ 2*C^2 * (‖K.defect f x‖^2 + h^2 * ‖K.delta f x‖^2) := by
  have h₁ := mul_le_mul_of_nonneg_right (D.ba x hx) (norm_nonneg (K.defect f x))
  rw [← norm_mul] at h₁
  have h₂ : ‖⟪D.b x,K.delta f x⟫‖ ≤ C*h*‖K.delta f x‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (D.bb x hx) (norm_nonneg _))
  unfold localError
  apply (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add h₁ h₂)) 2).trans
  nlinarith only [sq_nonneg (C*‖K.defect f x‖ - C*h*‖K.delta f x‖)]

end Moment

end Reference

end NonLocalLib.Application.I6.Graded
