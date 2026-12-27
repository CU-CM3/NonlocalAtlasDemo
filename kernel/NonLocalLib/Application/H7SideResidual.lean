module

public import NonLocalLib.Application.H7Kernels
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Galerkin orthogonality on the left and on the right of a coercive form

This auxiliary analysis does not assume symmetry of the one-sided differentiation form.
The second Galerkin problem uses the transpose, with the same conforming trial space.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.OneSided
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {i : X →ₗ[ℝ] H} {V : Submodule ℝ X}
    {B R W h β δ s α : ℝ} {m : X →ₗ[ℝ] X}

structure Bounds (a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (i : X →ₗ[ℝ] H) (B : ℝ) : Prop where
  one : 1 ≤ B
  incl : ∀ u, ‖i u‖ ≤ B * ‖u‖
  lower : ∀ u, ‖u‖^2 ≤ B * a u u
  upper : ∀ u v, |a u v| ≤ B * ‖u‖ * ‖v‖

theorem Bounds.nonneg (K : Bounds a i B) : 0 ≤ B := zero_le_one.trans K.one

theorem Bounds.flip (K : Bounds a i B) : Bounds a.flip i B where
  one := K.one
  incl := K.incl
  lower := K.lower
  upper x y := (K.upper y x).trans_eq (mul_right_comm _ _ _)

structure Response (a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (i : X →ₗ[ℝ] H) (V : Submodule ℝ X) where
  u : H → X
  uh : H → X
  weak : ∀ f y, a (u f) y = ⟪f,i y⟫
  test : ∀ f y, y ∈ V → a (uh f) y = ⟪f,i y⟫
  member : ∀ f, uh f ∈ V

namespace Response
variable (P : Response a i V) (D : Response a.flip i V)

def err (f : H) := P.u f - P.uh f

theorem orthogonal (f : H) {y : X} (hy : y ∈ V) : a (P.err f) y = 0 := by
  rw [err,map_sub,LinearMap.sub_apply,P.weak,P.test f y hy,sub_self]

theorem paired (f g : H) :
    ⟪i (P.err f),g⟫ = a (P.err f) (D.err g) := by
  change _ = a (P.err f) (D.u g - D.uh g)
  rw [map_sub,P.orthogonal f (D.member _),sub_zero,real_inner_comm]
  exact (D.weak g (P.err f)).symm

theorem cancel (f g : H) :
    ⟪i (P.err f),g⟫ = ⟪f,i (D.err g)⟫ := by
  rw [P.paired D,real_inner_comm _ f,D.paired P]
  rfl

end Response

end NonLocalLib.Application.H7.OneSided
