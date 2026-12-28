module

public import NonLocalLib.Application.H7FifthRates

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Recovering linearity and the Galerkin inverse on the real axis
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
variable {X H Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {i : X →ₗ[ℝ] H} {V : Submodule ℝ X}
  {B s c F : ℝ} {m : X →ₗ[ℝ] X}
variable {Z : Coordinates H E} {P : Response a i V}

theorem coordinate_ext (Z : Coordinates H E) {v w : E}
    (hx : Z.x v = Z.x w) (hy : Z.y v = Z.y w) : v = w := by
  have he := Z.size (v-w)
  rw [map_sub,map_sub,hx,hy,sub_self,sub_self,norm_zero,zero_pow (by norm_num : 2 ≠ 0),
    add_zero] at he
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he))

namespace RealAxis
variable (W : RealAxis Z)

theorem lift_add (x y : H) : W.lift (x+y) = W.lift x + W.lift y := by
  apply coordinate_ext Z
  · rw [W.re,map_add,W.re,W.re]
  · rw [W.im,map_add,W.im,W.im,add_zero]

theorem lift_smul (x : H) (r : ℝ) : W.lift (r • x) = r • W.lift x := by
  apply ext_inner_left ℂ
  intro y
  rw [← Complex.coe_smul,inner_smul_right]
  apply Complex.ext
  · rw [Z.re,Complex.mul_re,Z.re,W.re,W.re,W.im,W.im,inner_zero_right,add_zero,
      add_zero,real_inner_smul_right,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  · rw [Z.im,Complex.mul_im,Z.im,W.re,W.re,W.im,W.im,inner_zero_right,
      real_inner_smul_right,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    ring

def linear : H →ₗ[ℝ] E where
  toFun := W.lift
  map_add' := W.lift_add
  map_smul' r x := W.lift_smul x r

def trial (G : TrialSpace Y i V) := W.linear.comp G.embed.toLinearMap

theorem extends_real {S : H → H} (h : Z.Extends U S) (h₀ : S 0 = 0) (v : H) :
    U (W.lift v) = W.lift (S v) := by
  apply coordinate_ext Z
  · rw [(h _).1,W.re,W.re]
  · rw [(h _).2,W.im,W.im,h₀]

end RealAxis

namespace TrialSpace
variable (G : TrialSpace Y i V) (J : Bounds a i B)
include J

theorem response_unique (v : H) {w : X} (hw : w ∈ V)
    (he : ∀ y ∈ V, a w y = ⟪v,i y⟫) (P : Response a i V) : P.uh v = w := by
  have hs := J.lower (P.uh v-w)
  have hd := V.sub_mem (P.member v) hw
  rw [map_sub a,LinearMap.sub_apply,P.test v _ hd,he _ hd,sub_self,mul_zero] at hs
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (hs.antisymm (sq_nonneg _))))

theorem response_zero (P : Response a i V) : P.uh 0 = 0 := by
  exact response_unique J _ (V.zero_mem) (by intro _ _; simp) P

theorem response_right (P : Response a i V) (x : Y) :
    P.uh (G.embed (G.discrete a x)) = G.inject x := by
  apply response_unique J _ (G.member _)
  intro y hy
  obtain ⟨z,rfl⟩ := LinearMap.mem_range.mp (G.spans.ge hy)
  rw [G.same,G.embed.inner_map_map,G.discrete_eq]

theorem response_project (P : Response a i V) (v : H) :
    P.uh (G.embed (G.project v)) = P.uh v := by
  apply response_unique J _ (P.member _)
  intro y hy
  rw [P.test _ _ hy]
  obtain ⟨z,rfl⟩ := LinearMap.mem_range.mp (G.spans.ge hy)
  rw [G.same,G.embed.inner_map_map,G.project_eq]

end TrialSpace

#print axioms RealAxis.lift_smul
#print axioms TrialSpace.response_right

end NonLocalLib.Application.H7.Fifth
