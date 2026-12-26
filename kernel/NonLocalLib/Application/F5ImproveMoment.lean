module

public import NonLocalLib.Application.F5ImproveSmall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, a linear average defining the candidate normal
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

def axisHeight (e : X) := planeHeight e 0

theorem axisHeight_apply (e y : X) : axisHeight e y = ⟪e,y⟫ := by simp [axisHeight,planeHeight]

def probe (e x y : X) := axisHeight e y * fderiv ℝ (radial 0 (1/4)) y x

theorem probe_out (e x : X) (hy : y ∉ closedBall (0:X) (3/8)) : probe e x y = 0 := by
  have hh : y ∉ closedBall (0:X) (1/4) := fun h =>
    hy (closedBall_subset_closedBall (by norm_num) h)
  rw [probe,diff_radial_out (by norm_num : (0:ℝ) < 1/4) hh]
  simp

theorem probe_weight (e x : X) : WeightFn (probe e x) := by
  have h : ContDiff ℝ 1 (fderiv ℝ (radial (0:X) (1/4))) :=
    (radial_smooth _ _).fderiv_right (by norm_num)
  refine weight_supported ?_ (fun _ hy => probe_out e x hy)
  exact (plane_smooth₁ e 0).mul (h.clm_apply contDiff_const)

namespace Approx

variable (m : Approx b Ω E)

def moment (e : X) : X →ₗ[ℝ] ℝ where
  toFun x := broad n * m.area (probe e x)
  map_add' x y := by
    have hh : probe e (x+y) = probe e x + probe e y := by
      ext z
      rw [Pi.add_apply,probe,probe,probe,map_add,mul_add]
    rw [hh,m.area_add (probe_weight _ _) (probe_weight _ _),mul_add]
  map_smul' t x := by
    have hh : probe e (t • x) = t • probe e x := by
      ext z
      rw [Pi.smul_apply,probe,probe,map_smul,smul_eq_mul,smul_eq_mul]
      ring
    rw [hh,m.area_scale (probe_weight _ _),RingHom.id_apply,smul_eq_mul]
    ring

def newNormal (e : X) : X := flatCost e • e +
  (InnerProductSpace.toDual ℝ X).symm (m.moment e).toContinuousLinearMap

theorem newNormal_formula (e x : X) :
    ⟪m.newNormal e,x⟫ = flatCost e * ⟪e,x⟫ + broad n * m.area (probe e x) := by
  rw [newNormal,inner_add_left,real_inner_smul_left,InnerProductSpace.toDual_symm_apply]
  rfl

#print axioms newNormal_formula

end Approx

end NonLocalLib.Application.F5.ClassicalArea
