module

public import NonLocalLib.Application.F5SlabPrimitive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, height-weighted radial stationarity and exact cancellation
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

def sweep (x e : X) (a r : ℝ) :=
  planeHeight e a • push x 0 r 1 + antiradial x r • (fun _ => e)

theorem sweep_smooth (x e : X) (a r : ℝ) : ContDiff ℝ 2 (sweep x e a r) :=
  ((plane_smooth e a).smul (push_smooth x 0 r 1)).add
    ((antiradial_smooth x r).smul contDiff_const)

theorem sweep_support (x e : X) (a : ℝ) (hr : 0 < r) :
    tsupport (sweep x e a r) ⊆ closedBall x r :=
  (tsupport_add _ _).trans (union_subset
    ((tsupport_smul_subset_right (planeHeight e a) (push x 0 r 1)).trans (push_support _ _ _ hr))
    ((tsupport_smul_subset_left (antiradial x r) (fun _ => e)).trans (supported_ball (fun _ hy => antiradial_out hr hy))))

theorem proj_sum (b : OrthonormalBasis (Fin n) ℝ X) (hu : DifferentiableAt ℝ U y)
    (hw : DifferentiableAt ℝ W y) (v : X) :
    divPlane b (U+W) y v = divPlane b U y v + divPlane b W y v := by
  rw [divPlane,div_sum b hu hw,fderiv_add hu hw,divPlane,divPlane]
  change _ - ⟪v,fderiv ℝ U y v + fderiv ℝ W y v⟫ = _
  rw [inner_add_right]
  ring

theorem plane_product (b : OrthonormalBasis (Fin n) ℝ X) (hf : DifferentiableAt ℝ f y)
    (hu : DifferentiableAt ℝ U y) (v : X) :
    divPlane b (f • U) y v = f y * divPlane b U y v + fderiv ℝ f y (U y) -
      fderiv ℝ f y v * ⟪v,U y⟫ := by
  rw [plane_smul b hf hu,divPlane]
  ring

theorem sweep_formula (b : OrthonormalBasis (Fin n) ℝ X) (x e y : X) (a : ℝ)
    (hv : ‖v‖ = 1) (hr : 0 < r) :
    divPlane b (sweep x e a r) y v = planeHeight e a y *
      (rate x r y - 2*speed x r y*(⟪v,y-x⟫/r)^2) := by
  have hp := (plane_smooth e a).differentiable (by norm_num) y
  have hu := (push_smooth x (0:X) r 1).differentiable (by norm_num) y
  have hg := (antiradial_smooth x r).differentiable (by norm_num) y
  have hc : DifferentiableAt ℝ (fun _ : X => e) y := differentiableAt_const _
  have hzero : divPlane b (fun _ => e) y v = 0 := by simp [divPlane,div]
  have hpush : push x (0:X) r 1 y = radial x r y • (-(y-x)) := by
    change radial x r y • tilt x 0 r 1 y = _
    simp [tilt]
  rw [sweep,proj_sum b (hp.smul hu) (hg.smul hc),plane_product b hp hu,
    plane_product b hg hc,push_formula b x 0 y hv _ hr,hzero,
    plane_deriv,plane_deriv,antiradial_deriv _ _ _ hr,antiradial_deriv _ _ _ hr,hpush,
    real_inner_smul_right,real_inner_smul_right,inner_neg_right,inner_neg_right,
    real_inner_comm v (y-x),real_inner_comm v e,real_inner_comm e (y-x),height,
    inner_zero_left,inner_zero_right]
  ring

#print axioms sweep_formula

end NonLocalLib.Application.F5.ClassicalArea
