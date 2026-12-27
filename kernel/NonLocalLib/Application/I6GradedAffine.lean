module

public import NonLocalLib.Application.I6GradedChart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Average affine reconstruction in the physical coordinates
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

namespace Chart
variable (K : Chart d h) (f : Field d)


def slope := K.R.avg (K.grad f)
def constant := K.R.avg (fun x => K.u f x - ⟪K.slope f,K.loc x⟫)
def affine (z : Plane d) := K.constant f + ⟪K.slope f,z⟫

def defect (x : Plane d) := K.u f x - K.affine f (K.loc x)
def delta (x : Plane d) := K.grad f x - K.slope f
def mass := K.R.avg (K.curvature f)
def gradMass := K.R.avg (fun x => ‖K.grad f x‖^2)

theorem defect_cont : Continuous (K.defect f) :=
  (K.cont_u f).sub (continuous_const.add (continuous_const.inner K.cont))

theorem delta_cont : Continuous (K.delta f) := (K.cont_g f).sub continuous_const

theorem mass_nn : 0 ≤ K.mass f := K.R.avg_nonneg (K.curv_nn f)

theorem gradMass_nn : 0 ≤ K.gradMass f := K.R.avg_nonneg (fun _ => sq_nonneg _)

theorem gradient_error :
    K.R.avg (fun x => ‖K.delta f x‖^2) ≤ Region.pc d * h^2 * K.mass f :=
  K.R.variance (K.cont_g f) (K.cont_curv f) (K.curv_nn f) (K.along_grad f)

theorem affine_error :
    K.R.avg (fun x => ‖K.defect f x‖^2) ≤ (Region.pc d)^2 * h^4 * K.mass f := by
  have hp := Region.pc_pos d
  let g := fun x => K.u f x - ⟪K.slope f,K.loc x⟫
  have hg : Continuous g := (K.cont_u f).sub (continuous_const.inner K.cont)
  have hd := K.R.variance hg (g:=fun x => ‖K.delta f x‖^2) ((K.delta_cont f).norm.pow 2)
    (fun _ => sq_nonneg _) (K.along_remainder f (K.slope f))
  have he : K.defect f = fun x => g x - K.R.avg g := by
    funext x
    change K.u f x - (K.R.avg g + ⟪K.slope f,K.loc x⟫) = K.u f x - ⟪K.slope f,K.loc x⟫ - K.R.avg g
    ring
  rw [he]
  apply hd.trans
  exact (mul_le_mul_of_nonneg_left (K.gradient_error f)
    (mul_nonneg hp.le (sq_nonneg h))).trans_eq (by ring)

theorem mean_error :
    K.R.avg (fun x => ‖K.u f x - K.R.avg (K.u f)‖^2) ≤ Region.pc d * h^2 * K.gradMass f := by
  have hd := K.along_remainder f 0
  simp only [inner_zero_left,sub_zero] at hd
  exact K.R.variance (K.cont_u f) ((K.cont_g f).norm.pow 2) (fun _ => sq_nonneg _) hd

end Chart

end Reference

end NonLocalLib.Application.I6.Graded
