module

public import NonLocalLib.Application.F5SlabMonotone
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# F5, the plane coefficient is independent of scale and orientation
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

open scoped InnerProductSpace

def outward (x e : X) (r : ℝ) (y : X) := max (fderiv ℝ (radial x r) y e) 0

def flatCost (e : X) := ∫ y, outward 0 e 1 y

theorem outward_eq (x e y : X) (r : ℝ) :
    outward x e r y = max ((r^2)⁻¹ * (2*height x e y) * (-speed x r y)) 0 := by
  rw [outward,radial_deriv,height,real_inner_comm e (y-x)]

theorem flatCost_eq (hu : ‖e‖ = 1) (hv : ‖v‖ = 1) : flatCost e = flatCost v := by
  let L := (Submodule.span ℝ ({e-v} : Set X))ᗮ.reflection
  have he : L e = v := Submodule.reflection_sub (hu.trans hv.symm)
  have hh : (fun y => outward 0 v 1 (L y)) = outward 0 e 1 := by
    ext y
    rw [outward_eq,outward_eq,← he]
    simp [height,speed,rarg,L.inner_map_map]
  rw [flatCost,flatCost,← hh]
  exact L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding _

theorem scaled_cost (x e y : X) (hr : 0 < r) :
    r * outward x e r (y+x) = outward 0 e 1 (r⁻¹ • y) := by
  have h : speed x r (y+x) = speed 0 1 (r⁻¹ • y) := by
    unfold speed
    simp [rarg,norm_smul_of_nonneg (inv_nonneg.mpr hr.le),mul_pow,inv_pow]
  rw [outward_eq,outward_eq,h,mul_max_of_nonneg _ _ hr.le,mul_zero,height,height,
    add_sub_cancel_right,sub_zero,real_inner_smul_right]
  congr 1
  field_simp

theorem plane_integral (x e : X) (hr : 0 < r) :
    r * (∫ y, outward x e r y) = r^n * flatCost e := by
  rw [← integral_add_right_eq_self (outward x e r) x,← integral_const_mul]
  simp_rw [scaled_cost x e _ hr]
  rw [Measure.integral_comp_inv_smul_of_nonneg _ _ hr.le,smul_eq_mul]
  simp [flatCost,Space]

#print axioms flatCost_eq
#print axioms plane_integral

end NonLocalLib.Application.F5.ClassicalArea
