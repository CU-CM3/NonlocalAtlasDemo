module

public import NonLocalLib.Application.A7BallVectorBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · Control of the odd angular contribution
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.A7.Threshold

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup NonLocalLib.Application.A7.Fifth
open RadialMoment Jump.Square
open Real Module

variable {f : Space → ℝ} {a : ℝ}

theorem linear_cont (a : ℝ) : Continuous (Function.uncurry (linearPart a)) := by
  unfold Function.uncurry linearPart
  fun_prop

theorem linear_parity (a : ℝ) (hf : MemLp f 2 μ) :
    bilinear (linearPart a) f f = bilinear (linearPart a) (oddPart f) (oddPart f) := by
  have hs (x y) : linearPart a x y = linearPart a y x := by
    rw [linearPart,linearPart,add_comm,real_inner_comm x y]
  apply pair_parity (linear_cont a) hs (mem_one hf) (mem_one (odd_mem hf))
  intro x
  apply integrate_odd hf (by unfold linearPart; fun_prop)
  intro y
  unfold linearPart h
  rw [q_neg,inner_neg_right,mul_neg]

theorem linear_row (a : ℝ) (hf : MemLp f 2 μ) (x : Space) :
    applyRow (linearPart a) f x =
      h a x*⟪vector (fun _ => 1) f,x⟫ + 1*⟪vector (h a) f,x⟫ := by
  have hj : Continuous (fun y => h a y * ⟪x,y⟫) := by fun_prop
  rw [real_inner_comm x (vector (fun _ => 1) f),real_inner_comm x (vector (h a) f),
    vector_pair hf continuous_const,vector_pair hf (h_cont _),one_mul]
  simp only [one_mul,applyRow,linearPart,add_mul]
  rw [integral_add (weight_int (mem_one hf) (show Continuous (fun y => h a x * ⟪x,y⟫) by fun_prop))
    (weight_int (mem_one hf) hj),int_factor]

theorem linear_pair (a : ℝ) (hf : MemLp f 2 μ) :
    bilinear (linearPart a) f f =
      2*⟪vector (fun _ => 1) f,vector (h a) f⟫ := by
  unfold bilinear
  simp_rw [linear_row a hf]
  have hi : Continuous (fun x => h a x*⟪vector (fun _ => 1) f,x⟫) := by fun_prop
  have hj : Continuous (fun x => 1*⟪vector (h a) f,x⟫) := by fun_prop
  rw [int_add (mem_one hf) hi hj,← vector_pair hf (h_cont a),← vector_pair hf continuous_const,
    real_inner_comm (vector (h a) f),two_mul]

theorem Tuned.linear_bound (ha : Tuned a) (hf : MemLp f 2 μ) :
    bilinear (linearPart a) f f ≤ (49/50)*V * power f := by
  let b := Threshold.vector (fun _ => 1) f
  let c := Threshold.vector (h a) f
  have h₁ := vector_bound hf continuous_const (show Radial (fun _ : Space => (1:ℝ))
    from fun _ _ _ => rfl)
  simp only [one_pow,one_mul,int_inv] at h₁
  have hr : Radial (h a) := by intro x y he; unfold h; rw [radial_q x y he]
  have h₂ := vector_bound hf (h_cont a) hr
  have h₃ := sq_nonneg ‖b-c‖
  rw [norm_sub_sq_real] at h₃
  rw [linear_pair _ hf]
  unfold b c at h₃
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_right ha.bound_constant (power_nonneg f)]

end NonLocalLib.Application.A7.Threshold
