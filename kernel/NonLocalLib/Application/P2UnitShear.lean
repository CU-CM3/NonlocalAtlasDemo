module

public import NonLocalLib.Kernel.ConcentratingShear
public import NonLocalLib.Kernel.UnitBoxVolume
public import NonLocalLib.Application.P2BodyLinear
public import NonLocalLib.Application.P2BodyElastic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# P2 · An injective shear with zero elastic energy

This tests a reading of (28) with pointwise time derivatives, finite
spatial slices and no condition joining the slices in time. It leaves
the instantaneous force equality (31) intact.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P2.Slab

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.EdgeKernel NonLocalLib.Kernel.Interaction Function

open NonLocalLib.Kernel.ConcentratingShear NonLocalLib.Kernel.UnitBox
open NonLocalLib.Application.P2.Body

abbrev cube := box (Fin 3)
abbrev μ := volumeOn cube

instance finite_volume : IsFiniteMeasure μ := volume_finite bounded

theorem cube_ae : ∀ᵐ x ∂μ, x ∈ cube := ae_restrict_mem measurable

def axis : Vec3 := !₂[0,1,0]

@[simp] theorem axis_norm : ‖axis‖ = 1 := by
  norm_num [axis,EuclideanSpace.norm_eq,Fin.sum_univ_succ]

def position (t : ℝ) (x : Vec3) := x + shift t (x 0) • axis
def velocity (t : ℝ) (x : Vec3) := speed t (x 0) • axis
def loading (t : ℝ) (x : Vec3) := accel t (x 0) • axis

theorem injective (t : ℝ) : Injective (position t) := by
  intro x y hxy
  have he : x 0 = y 0 := by
    have e := congrArg (fun v : Vec3 => v 0) hxy
    simpa [position,axis] using e
  unfold position at hxy
  rw [he] at hxy
  exact add_right_cancel hxy

theorem bounded_shift (t : ℝ) {x : Vec3} (hx : x ∈ cube) : ‖position t x - x‖ ≤ 1 := by
  have h := shift_bounds t (coord hx 0).1
  simpa [position,norm_smul,Real.norm_eq_abs,abs_of_nonneg h.1] using h.2

theorem trajectories (t : ℝ) {x : Vec3} (hx : x ∈ cube) :
    HasDerivAt (fun s => position s x) (velocity t x) t ∧
    HasDerivAt (fun s => velocity s x) (loading t x) t :=
  ⟨((shift_deriv t (coord hx 0).1).smul_const axis).const_add x,
   (speed_deriv t (coord hx 0).1).smul_const axis⟩

theorem balance (δ t : ℝ) :
    Motion μ (fun x => ball x δ) (localize δ (fun _ _ => 0)) (fun _ => 1)
      (loading t) (loading t) := by
  filter_upwards with x
  simp [localize,net,directed]

theorem zero_elastic (Y : Field μ) :
    HasFDerivAt (fun _ : Field μ => (0:ℝ)) (innerSL ℝ (0 : Field μ)) Y := by
  rw [map_zero]
  exact hasFDerivAt_const _ _

end NonLocalLib.Application.P2.Slab
