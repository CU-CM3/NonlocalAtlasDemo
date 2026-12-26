module

public import NonLocalLib.Application.F5StationaryRadial
public import NonLocalLib.Application.F5StationarySlopes
public import NonLocalLib.Application.F5StationaryStationarity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, tilted radial variations and the projected divergence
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

theorem rarg_deriv (x y v : X) (r : ℝ) :
    fderiv ℝ (rarg x r) y v = (r^2)⁻¹ * (2*⟪y-x,v⟫) := by
  have h : HasFDerivAt (fun z : X => z-x) (ContinuousLinearMap.id ℝ X) y :=
    (hasFDerivAt_id y).sub_const _
  have h' := h.norm_sq.fun_const_smul ((r^2)⁻¹)
  change fderiv ℝ (fun z : X => (r^2)⁻¹ • ‖z-x‖^2) y v = _
  rw [h'.fderiv]
  simp [two_mul,inner_sub_left]

theorem radial_deriv (x y v : X) (r : ℝ) :
    fderiv ℝ (radial x r) y v = (r^2)⁻¹ * (2*⟪y-x,v⟫) * (-speed x r y) := by
  have ht := roof_deriv (rarg x r y)
  have hc := (rarg_smooth x r).differentiable (by norm_num) y
  rw [radial,fderiv_comp y ht.differentiableAt hc,ht.hasFDerivAt.fderiv,
    ContinuousLinearMap.comp_apply,rarg_deriv]
  rfl

def tilt (x e : X) (r A : ℝ) (y : X) := r • e + (-A) • (y-x)

def push (x e : X) (r A : ℝ) := radial x r • tilt x e r A

theorem tilt_smooth (x e : X) (r A : ℝ) : ContDiff ℝ 2 (tilt x e r A) :=
  by
    unfold tilt
    fun_prop

theorem push_smooth (x e : X) (r A : ℝ) : ContDiff ℝ 2 (push x e r A) :=
  (radial_smooth x r).smul (tilt_smooth _ _ _ _)

theorem push_support (x e : X) (A : ℝ) (hr : 0 < r) :
    tsupport (push x e r A) ⊆ closedBall x r :=
  (tsupport_smul_subset_left _ _).trans (supported_ball (fun _ hy => radial_out hr hy))

theorem tilt_deriv (x e y v : X) (r A : ℝ) :
    fderiv ℝ (tilt x e r A) y v = (-A) • v := by
  have h : HasFDerivAt (fun z : X => z-x) (ContinuousLinearMap.id ℝ X) y :=
    (hasFDerivAt_id y).sub_const _
  have h' := (h.fun_const_smul (-A)).const_add (r • e)
  exact congrArg (fun L : X →L[ℝ] X => L v) h'.fderiv

theorem tilt_div (b : OrthonormalBasis (Fin n) ℝ X) (x e y : X) (r A : ℝ) :
    div b (tilt x e r A) y = -(n:ℝ)*A := by
  simp [div,tilt_deriv,real_inner_smul_right,b.norm_eq_one]

theorem plane_smul (b : OrthonormalBasis (Fin n) ℝ X) (hf : DifferentiableAt ℝ f y)
    (hu : DifferentiableAt ℝ U y) (v : X) :
    divPlane b (f • U) y v = f y * div b U y + fderiv ℝ f y (U y) -
      (f y * ⟪v,fderiv ℝ U y v⟫ + fderiv ℝ f y v * ⟪v,U y⟫) := by
  rw [divPlane,div_smul b hf hu,fderiv_smul hf hu]
  change _ - ⟪v,f y • (fderiv ℝ U y v) + fderiv ℝ f y v • U y⟫ = _
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]

theorem push_formula (b : OrthonormalBasis (Fin n) ℝ X) (x e y : X)
    (hv : ‖v‖ = 1) (A : ℝ) (hr : 0 < r) :
    divPlane b (push x e r A) y v = A * rate x r y +
      speed x r y * (-(2*height x e y/r) + 2*(⟪v,y-x⟫/r)*⟪v,e⟫ - 2*A*(⟪v,y-x⟫/r)^2) := by
  rw [push,plane_smul b ((radial_smooth x r).differentiable (by norm_num) _)
    ((tilt_smooth x e r A).differentiable (by norm_num) _),tilt_div,tilt_deriv,
    radial_deriv,radial_deriv,real_inner_smul_right,real_inner_self_eq_norm_sq,hv,tilt,
    inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_comm e (y-x),real_inner_comm v (y-x),rate,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,spread,rarg,height]
  field_simp
  ring

theorem push_le (b : OrthonormalBasis (Fin n) ℝ X) (x y : X)
    (hu : ‖e‖ = 1) (hv : ‖v‖ = 1) (ha : 0 < A) (hr : 0 < r) :
    divPlane b (push x e r A) y v ≤ A * rate x r y +
      speed x r y * (-(2*height x e y/r) + A⁻¹) := by
  have h : |⟪v,e⟫| ≤ 1 := by simpa [hv,hu] using abs_real_inner_le_norm v e
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,one_pow] at hh
  rw [push_formula b x e y hv A hr]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (speed_nn _ _ _)
  set a := ⟪v,y-x⟫/r
  apply (mul_le_mul_iff_right₀ ha).mp
  rw [mul_add A _ (A⁻¹),mul_inv_cancel₀ ha.ne']
  linarith [sq_nonneg (⟪v,e⟫ - A*a),sq_nonneg (A*a)]

#print axioms push_le

end NonLocalLib.Application.F5.ClassicalArea
