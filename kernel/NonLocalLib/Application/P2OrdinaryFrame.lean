module

public import NonLocalLib.Application.P2Lengths
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P2 · A measurable auxiliary direction in three dimensions
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P2.Ordinary
open MeasureTheory Filter Topology Set NonLocalLib.Kernel.EdgeKernel
open scoped RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

def axis (i : Fin 3) : Vec3 := EuclideanSpace.single i 1

theorem axis_unit (i : Fin 3) : ‖axis i‖ = 1 := by
  simp [axis,EuclideanSpace.single]

theorem axis_coord (i : Fin 3) (z : Vec3) : ⟪axis i,z⟫ = z i := by
  simp [axis,EuclideanSpace.inner_single_left]

theorem axis_orth (i j : Fin 3) (h : i ≠ j) : ⟪axis i,axis j⟫ = 0 := by
  rw [axis_coord]
  simp [axis,h]

def perpendicular (z : Vec3) := z 2 • axis 1 - z 1 • axis 2

theorem perpendicular_meas : Measurable perpendicular := by
  apply Continuous.measurable
  unfold perpendicular
  fun_prop

theorem perpendicular_orth (z : Vec3) :
    ⟪perpendicular z,z⟫ = 0 ∧ ⟪perpendicular z,axis 0⟫ = 0 := by
  unfold perpendicular
  simp only [inner_sub_left,real_inner_smul_left,axis_orth 1 0 (by decide),
    axis_orth 2 0 (by decide),axis_coord]
  constructor <;> ring

/-- Unit direction orthogonal to the bond and the first coordinate axis.
The exceptional case includes both poles of the sphere. -/
def side (z : Vec3) : Vec3 :=
  if perpendicular z = 0 then axis 1 else ‖perpendicular z‖⁻¹ • perpendicular z

theorem side_meas : Measurable side := by
  exact Measurable.ite (measurableSet_eq_fun perpendicular_meas measurable_const)
    measurable_const (perpendicular_meas.norm.inv.smul perpendicular_meas)

theorem side_unit (z : Vec3) : ‖side z‖ = 1 := by
  unfold side
  split
  · exact axis_unit _
  · rename_i h
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem side_orth (z : Vec3) : ⟪side z,z⟫ = 0 ∧ ⟪side z,axis 0⟫ = 0 := by
  unfold side
  split
  · rename_i h
    have hh := congrArg (fun v => ⟪v,axis 2⟫) h
    simp only [perpendicular, inner_sub_left, real_inner_smul_left,axis_orth 1 2 (by decide),
      real_inner_self_eq_norm_sq,axis_unit,inner_zero_left] at hh
    rw [axis_coord]
    exact ⟨by linarith,axis_orth 1 0 (by decide)⟩
  · simp only [real_inner_smul_left, (perpendicular_orth z).1, (perpendicular_orth z).2,
      mul_zero,and_self]

#print axioms side_orth

end NonLocalLib.Application.P2.Ordinary
