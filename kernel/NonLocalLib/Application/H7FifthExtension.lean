module

public import NonLocalLib.Application.H7FifthLift

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Complex linear extension of any real pivot map
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open NonLocalLib.Application.H7.OneSided
open Real Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {T U : E →ₗ[ℂ] E} {f g u v : E} {z w : ℂ} {K d θ α τ t R r φ : ℝ}
open NonLocalLib.Application.H9Continue
open NonLocalLib.Kernel.SectorIntegral
open Direction Power UnitGrid
open NonLocalLib.Application.H7Continue (b)
variable {X H Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {i : X →ₗ[ℝ] H} {V : Submodule ℝ X}
  {B s c F : ℝ} {m : X →ₗ[ℝ] X}
variable {Z : Coordinates H E} {P : Response a i V}
open Slide


namespace RealAxis
variable (W : RealAxis Z)

include W in
theorem x_smul (z : ℂ) (f : E) : Z.x (z • f) = z.re • Z.x f - z.im • Z.y f := by
  apply ext_inner_left ℝ
  intro u
  rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right]
  have hx := Z.re (W.lift u) (z • f)
  rw [inner_smul_right,Complex.mul_re,Z.re,Z.im,W.re,W.im,inner_zero_left,inner_zero_left,
    inner_zero_left,add_zero,add_zero,sub_zero] at hx
  exact hx.symm

include W in
theorem y_smul (z : ℂ) (f : E) : Z.y (z • f) = z.re • Z.y f + z.im • Z.x f := by
  apply ext_inner_left ℝ
  intro u
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  have hx := Z.im (W.lift u) (z • f)
  rw [inner_smul_right,Complex.mul_im,Z.re,Z.im,W.re,W.im,inner_zero_left,inner_zero_left,
    inner_zero_left,add_zero,sub_zero,sub_zero] at hx
  exact hx.symm

def pair (u v : H) := W.lift u + Complex.I • W.lift v

theorem pair_x (u v : H) : Z.x (W.pair u v) = u := by
  rw [pair,map_add,W.x_smul,W.re,W.re,W.im]
  simp

theorem pair_y (u v : H) : Z.y (W.pair u v) = v := by
  rw [pair,map_add,W.y_smul,W.im,W.re,W.im]
  simp

def complexify (R : H →ₗ[ℝ] H) : E →ₗ[ℂ] E where
  toFun f := W.pair (R (Z.x f)) (R (Z.y f))
  map_add' f g := by
    apply coordinate_ext Z
    · rw [W.pair_x,map_add,map_add,map_add,W.pair_x,W.pair_x]
    · rw [W.pair_y,map_add,map_add,map_add,W.pair_y,W.pair_y]
  map_smul' z f := by
    apply coordinate_ext Z
    · rw [W.pair_x,W.x_smul,W.x_smul,W.pair_x,W.pair_y,map_sub,map_smul,map_smul]
      rfl
    · rw [W.pair_y,W.y_smul,W.y_smul,W.pair_y,W.pair_x,map_add,map_smul,map_smul]
      rfl

theorem complexifies (R : H →ₗ[ℝ] H) : Z.Extends (W.complexify R) R :=
  fun _ => ⟨W.pair_x _ _,W.pair_y _ _⟩

#print axioms complexifies

end RealAxis

end NonLocalLib.Application.H7.Fifth
