module

public import NonLocalLib.Application.I3Potential
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace NonLocalLib.Application.I3

open NonLocalLib.Kernel

/-!
# I3 · Solving the nonresonant Dirichlet problem

Use the global Sobolev energy representation. R is interior restriction,
D is the half-order Laplacian in the quadratic form of Lemma 2.3.
The compact restriction on homogeneous variations is Rellich's theorem.
-/

structure Sobolev {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  W : Submodule ℝ E
  R : E →L[ℝ] Field μ
  D : E →L[ℝ] Field ν
  norm : ∀ w : W, ‖w‖^2 ≤ ‖D w‖^2 + ‖R w‖^2
  compact : IsCompactOperator (R.comp W.subtypeL)
  interior : DenseRange (fun w : W => R w)

end NonLocalLib.Application.I3

namespace NonLocalLib.Application.I3.Sobolev

open NonLocalLib.Kernel

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Sobolev μ ν E) (a : Potential μ)

def B : E →L[ℝ] E →L[ℝ] ℝ :=
  (Variational.pivotLoad S.D).comp S.D + (Variational.pivotLoad S.R).comp (a.op.comp S.R)

theorem form (u v : E) :
    S.B a u v = ⟪S.D u,S.D v⟫ + ⟪a.op (S.R u),S.R v⟫ := rfl

theorem symmetric (u v : E) : S.B a u v = S.B a v u := by
  rw [form,form,a.symm,real_inner_comm (S.D v) (S.D u)]

def restriction : S.W →L[ℝ] S.W →L[ℝ] ℝ :=
  (S.B a).bilinearComp S.W.subtypeL S.W.subtypeL

/-- Condition (1-1) on the smaller homogeneous variation space. -/
def Nonresonant := ∀ u : S.W, (∀ w : S.W, S.B a u w = 0) → u = 0

theorem homogeneous (h : S.Nonresonant a) (u : S.W)
    (e : S.restriction a u = 0) : u = 0 := by
  apply h u
  intro w
  change S.restriction a u w = 0
  rw [e]
  rfl

def shift : S.W →L[ℝ] S.W →L[ℝ] ℝ :=
  ((a.bound + 1) • Variational.pivotLoad (S.R.comp S.W.subtypeL)).comp
    (S.R.comp S.W.subtypeL)

theorem compact_shift : IsCompactOperator (S.shift a) :=
  S.compact.clm_comp ((a.bound+1) • Variational.pivotLoad (S.R.comp S.W.subtypeL))

theorem coercive : IsCoercive (S.restriction a + S.shift a) := by
  refine ⟨1,zero_lt_one,fun w => ?_⟩
  change 1 * ‖w‖ * ‖w‖ ≤ S.B a w w + (a.bound + 1) * ⟪S.R w,S.R w⟫
  rw [form,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  linarith only [S.norm w,a.lower (S.R w)]

variable [CompleteSpace S.W] {a}

theorem bijective (h : S.Nonresonant a) : Function.Bijective (S.restriction a) :=
  Lifting.bijective_of_compact_shift _ _ (S.coercive a) (S.compact_shift a) (S.homogeneous a h)

def rhs (a : Potential μ) : E →L[ℝ] S.W →L[ℝ] ℝ :=
  (S.B a).bilinearComp (ContinuousLinearMap.id ℝ E) S.W.subtypeL

def inverse (h : S.Nonresonant a) : StrongDual ℝ S.W →ₗ[ℝ] S.W :=
  (LinearEquiv.ofBijective (S.restriction a).toLinearMap (S.bijective h)).symm.toLinearMap

theorem invert (h : S.Nonresonant a) (d : StrongDual ℝ S.W) :
    S.restriction a (S.inverse h d) = d :=
  (LinearEquiv.ofBijective (S.restriction a).toLinearMap (S.bijective h)).apply_symm_apply d

def solution (h : S.Nonresonant a) : E →ₗ[ℝ] E :=
  LinearMap.id - S.W.subtype.comp ((S.inverse h).comp (S.rhs a).toLinearMap)

theorem trace (h : S.Nonresonant a) (f : E) : S.solution h f - f ∈ S.W := by
  change f - (S.inverse h (S.rhs a f) : E) - f ∈ S.W
  rw [sub_right_comm,sub_self,zero_sub]
  exact S.W.neg_mem (S.inverse h _).property

theorem test (h : S.Nonresonant a) (f v : E) (hv : v ∈ S.W) :
    S.B a (S.solution h f) v = 0 := by
  change S.B a (f - (S.inverse h (S.rhs a f) : E)) v = 0
  rw [map_sub]
  change S.rhs a f ⟨v,hv⟩ - S.restriction a (S.inverse h (S.rhs a f)) ⟨v,hv⟩ = 0
  rw [S.invert,sub_self]

theorem solve_unique (h : S.Nonresonant a) (f u : E)
    (m : u-f ∈ S.W) (s : ∀ w ∈ S.W, S.B a u w = 0) : u = S.solution h f := by
  have j : u - S.solution h f ∈ S.W := by
    rw [← sub_sub_sub_cancel_right u (S.solution h f) f]
    exact S.W.sub_mem m (S.trace h f)
  have e : (⟨u - S.solution h f,j⟩ : S.W) = 0 := by
    apply h
    intro w
    change S.B a (u - S.solution h f) w = 0
    rw [map_sub]
    change S.B a u w - S.B a (S.solution h f) w = 0
    rw [s w w.property,S.test h f w w.property,sub_zero]
  exact sub_eq_zero.mp (congrArg S.W.subtype e)

#print axioms solve_unique

end NonLocalLib.Application.I3.Sobolev
end
