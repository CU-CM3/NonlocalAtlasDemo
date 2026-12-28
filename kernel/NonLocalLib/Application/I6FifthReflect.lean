module

public import NonLocalLib.Application.I6FifthDisk
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reflection symmetry for the tent weight projected to a flat face
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d : ℕ}
namespace Sheet.Disk
variable {U : Sheet d} (D : Disk U)

open scoped Classical

def center := D.z+D.z+U.v

theorem level_reflection (x : Plane d) :
    U.level (D.center-x) = 1-U.level x := by
  have he : D.center-x = (D.z + (D.z-x)) + (1:ℝ) • U.v := by
    rw [center,one_smul]
    abel
  rw [he,U.vertical,D.flat,D.flat,add_sub_cancel_left,map_sub,map_sub]
  ring

theorem foot_reflection (x : Plane d) :
    U.foot (D.center-x) = D.z+(D.z-U.foot x) := by
  rw [foot,D.level_reflection,foot,center,sub_smul,one_smul]
  abel

theorem tent_reflection (x : Plane d) :
    D.tent (D.z+(D.z-x)) = D.tent x := by
  rw [tent,tent,dist_eq_norm,add_sub_cancel_left,← dist_eq_norm,dist_comm]

def deviation (g : Plane d) (x : Plane d) :=
  D.tent x * ⟪g,x-D.z⟫

theorem dev_cont (g : Plane d) : Continuous (D.deviation g) :=
  D.continuous_tent.mul (continuous_const.inner (continuous_id.sub continuous_const))

theorem dev_odd (g x : Plane d) :
    D.deviation g (D.z+(D.z-x)) = -D.deviation g x := by
  rw [deviation,deviation,D.tent_reflection,add_sub_cancel_left,
    inner_sub_right,inner_sub_right]
  ring

theorem mean (g : Plane d) : (∫ z, D.deviation g z ∂U.face) = 0 := by
  let f := (U.tube 1).indicator (fun x => D.deviation g (U.foot x))
  have ht (x : Plane d) :
      f x = if U.level x ∈ Icc (0:ℝ) 1 then D.deviation g (U.foot x) else 0 := by
    by_cases hx : U.foot x ∈ U.patch
    · simp [f,Set.indicator,tube,band,hx]
    have he : D.deviation g (U.foot x) = 0 := by
      rw [deviation,D.supported _ (U.foot_zero x) hx,zero_mul]
    simp [f,Set.indicator,he]
  have ho (x : Plane d) : f (D.center-x) = -f x := by
    rw [ht,ht,D.level_reflection,D.foot_reflection,D.dev_odd]
    have he : 1-U.level x ∈ Icc (0:ℝ) 1 ↔ U.level x ∈ Icc (0:ℝ) 1 := by
      rw [mem_Icc,mem_Icc]
      constructor <;> rintro ⟨h₀,h₁⟩ <;> constructor <;> linarith
    simp only [he]
    split <;> simp
  have h := integral_sub_left_eq_self f volume D.center
  simp_rw [ho,integral_neg] at h
  rw [face,integral_map U.foot_cont.measurable.aemeasurable
    (D.dev_cont g).aestronglyMeasurable,← integral_indicator (U.tube_compact 1).measurableSet]
  change (∫ x, f x) = 0
  linarith only [h]

#print axioms mean

end Sheet.Disk

end NonLocalLib.Application.I6.Graded.Fifth
