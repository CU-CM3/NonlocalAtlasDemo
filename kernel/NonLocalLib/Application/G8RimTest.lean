module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8RimLabels
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · The inward linear test and the continuum operator near the rim
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.Rim

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

def line (x : Plane) := -x 0

def ρ (_ : Plane) := density

theorem line_eq (x : Plane) : line x = -(⟪axis,x⟫) := by
  simp [axis,e,EuclideanSpace.inner_single_left,line]

theorem line_smooth : ContDiff ℝ 3 line := by
  have he : line = fun x => -⟪axis,x⟫ := funext line_eq
  rw [he]
  exact (contDiff_const.inner ℝ contDiff_id).neg

theorem line_deriv (x : Plane) : D line x = -(innerSL ℝ axis) := by
  have he : line = ⇑(-(innerSL ℝ axis)) := funext line_eq
  rw [D,he,ContinuousLinearMap.fderiv]

theorem line_zero (x : Plane) : H line x = 0 := by
  have he : D line = fun _ => -(innerSL ℝ axis) := funext line_deriv
  simp [H,he]

theorem test_bounds (h : ℝ) (x : Plane) : Debias.Smooth line x h 2 0 0 := by
  refine ⟨⟨by norm_num,le_rfl,le_rfl⟩,line_smooth.contDiffOn,?_,?_,?_⟩
  · intro y _
    rw [line_deriv,norm_neg,innerSL_apply_norm,unit]; norm_num
  · intro y _
    rw [line_zero,ContinuousLinearMap.opNorm_zero,mul_zero]
  intro y _ z _
  have hz : directional line z = (fun _ => 0) := by funext v; simp [directional,line_zero]
  simp [hz]

theorem density_deriv (x : Plane) : D ρ x = 0 := by unfold D ρ; simp

theorem constant_mul (x : Plane) (h : ℝ) : Debias.Density ρ x h density 0 := by
  have hp := density_pos.le
  exact ⟨⟨hp,le_rfl⟩,by simp [ρ,abs_of_pos density_pos],by rw [density_deriv,norm_zero,mul_zero]; exact hp,
    fun _ _ => differentiableAt_const _,fun _ _ => by rw [density_deriv,density_deriv,sub_self,norm_zero,mul_zero]⟩

theorem classical_value {x : Plane} (hx : 0 < closest x) :
    Debias.continuum γ ρ line x = -density * D γ x axis := by
  have hd : DifferentiableAt ℝ (D line) x := by
    rw [show D line = fun _ => -(innerSL ℝ axis) from funext line_deriv]
    exact differentiableAt_const _
  rw [Debias.continuum_eq ((smooth hx).differentiableAt (by norm_num))
    (show DifferentiableAt ℝ ρ x from differentiableAt_const _) hd density_pos]
  simp [Debias.limit,Debias.hessAt,Debias.gradAt,line_zero,line_deriv,density_deriv,ρ,
    axis,e,innerSL_apply_apply,EuclideanSpace.inner_single_left,EuclideanSpace.single]

end NonLocalLib.Application.G8.Rim
