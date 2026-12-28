module

public import NonLocalLib.Application.H7FifthLift

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Linearity of the exact and discrete weak inverse maps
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


variable (J : Bounds a i B) (P : Response a i V)
include J in
theorem weak_unique (v : H) {u : X} (he : ∀ y, a u y = ⟪v,i y⟫) : P.u v = u := by
  have hs := J.lower (P.u v - u)
  rw [map_sub a,LinearMap.sub_apply,P.weak,he,sub_self,mul_zero] at hs
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (hs.antisymm (sq_nonneg _))))

def inverseMap (J : Bounds a i B) (P : Response a i V) : H →ₗ[ℝ] X where
  toFun := P.u
  map_add' f g := by
    apply weak_unique J
    intro y
    rw [map_add,LinearMap.add_apply,P.weak,P.weak,inner_add_left]
  map_smul' r f := by
    apply weak_unique J
    intro y
    rw [map_smul,LinearMap.smul_apply,P.weak,real_inner_smul_left]
    rfl

def discreteMap (J : Bounds a i B) (P : Response a i V) : H →ₗ[ℝ] X where
  toFun := P.uh
  map_add' f g := by
    apply TrialSpace.response_unique J _ (V.add_mem (P.member f) (P.member g))
    intro y hy
    rw [map_add,LinearMap.add_apply,P.test _ _ hy,P.test _ _ hy,inner_add_left]
  map_smul' r f := by
    apply TrialSpace.response_unique J _ (V.smul_mem r (P.member f))
    intro y hy
    rw [map_smul,LinearMap.smul_apply,P.test _ _ hy,real_inner_smul_left]
    rfl

include J in
theorem inverse_zero : (i ∘ P.u) 0 = 0 := (i.comp (inverseMap J P)).map_zero

#print axioms inverseMap
#print axioms discreteMap

end NonLocalLib.Application.H7.Fifth
