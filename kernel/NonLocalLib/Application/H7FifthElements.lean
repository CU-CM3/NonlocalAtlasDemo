module

public import NonLocalLib.Application.H7FifthBothForms

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · The finite-dimensional continuous piecewise affine trial space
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
variable [CompleteSpace H] {L : Direction i m}
  {Rgt : Direction i (LinearMap.id-m)} {e k : H}
  {m' : X →ₗ[ℝ] X} {M : Direction i m'}
variable {N : ℕ} {h : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]


omit [CompleteSpace H] in
theorem slope_injective (O : Oriented a L Rgt s c F) (J : Bounds a i B) :
    Function.Injective L.d := by
  apply (injective_iff_map_eq_zero L.d).mpr
  intro x hx
  have h := J.lower x
  have h₀ : L.frac O.order.2 x = 0 := by
    rw [L.frac_eq,hx,← op_eq _ (sub_pos.mpr O.order.2),map_zero]
  rw [O.pairing,h₀,inner_zero_left,mul_zero,mul_zero] at h
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))

theorem embedding_injective (O : Oriented a L Rgt s c F) (J : Bounds a i B) :
    Function.Injective i := by
  intro x y h
  apply slope_injective O J
  apply L.S.first_injective
  rw [L.primitive,L.primitive,h]

namespace UnitMesh
variable (G : Uniform ι h) (A : Reading L M e)

/-- Piecewise constant derivative, hence continuous piecewise affine field
with homogeneous endpoint traces. -/
def elements : Submodule ℝ X := G.flat.comap (A.J.toLinearEquiv.toLinearMap.comp L.d)

omit [Fintype ι] [DecidableEq ι] [CompleteSpace H] in
theorem trial : G.Trial A (elements G A) := fun _ => Iff.rfl

omit [Fintype ι] in
theorem affine {x : X} (hx : x ∈ elements G A) (j : ι) :
    ∃ b d : ℝ, ∀ᵐ y ∂(volume : Measure ℝ), y ∈ (G.C j).set →
      A.J (i x) y = b + y*d ∧ A.J (L.d x) y = d :=
  G.affine A ((trial G A x).mp hx) j

omit [CompleteSpace H] in
theorem finite (hi : Function.Injective L.d) :
    FiniteDimensional ℝ (elements G A) := by
  let V := elements G A
  let D := A.J.toLinearEquiv.toLinearMap.comp L.d
  let R : V →ₗ[ℝ] G.flat := (D.comp V.subtype).codRestrict G.flat (fun x => x.property)
  refine Module.Finite.of_injective R ?_
  intro x y he
  exact Subtype.ext (hi (A.J.injective (congrArg Subtype.val he)))

omit [CompleteSpace H] in
theorem finite_pivot (hi : Function.Injective L.d) :
    FiniteDimensional ℝ (TrialSpace.image i (elements G A)) := by
  let := finite G A hi
  exact Module.Finite.range _

#print axioms finite_pivot
#print axioms affine

end UnitMesh

end NonLocalLib.Application.H7.Fifth
