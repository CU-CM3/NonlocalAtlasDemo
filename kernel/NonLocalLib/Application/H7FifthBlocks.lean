module

public import NonLocalLib.Application.H7FifthSteps
public import NonLocalLib.Application.H7FifthElements

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Cell basis for piecewise constant derivatives in either direction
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
variable  {L : Direction i m}
  {Rgt : Direction i (LinearMap.id-m)} {e k : H}
  {m' : X →ₗ[ℝ] X} {M : Direction i m'}
variable {N : ℕ} {h : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (A : Reading L M e) (A' : Reading M L e)


namespace UnitMesh

def block (L : Direction i m) (e : H) (j : Fin N) :=
  L.S.move (cell j).lo e - L.S.move (cell j).hi e

theorem block_value (j : Fin N) : ∀ᵐ x ∂Slide.segment,
    A.J (block L e j) x = (cell j).set.indicator (fun _ => (1:ℝ)) x := by
  have hl : (cell j).lo ∈ Icc (0:ℝ) 1 :=
    ⟨(cell j).first,(cell j).lt.le.trans (cell j).last⟩
  have hr : (cell j).hi ∈ Icc (0:ℝ) 1 :=
    ⟨(cell j).first.trans (cell j).lt.le,(cell j).last⟩
  rw [block,map_sub]
  filter_upwards [shifted_one A hl,shifted_one A hr,
    Lp.coeFn_sub (A.J (L.S.move (cell j).lo e)) (A.J (L.S.move (cell j).hi e))] with x hx hy hd
  rw [hd,Pi.sub_apply,hx,hy]
  simp only [Cell.set,indicator_apply,mem_Ioc]
  have ht := (cell j).lt
  have hh := (cell j).last
  split_ifs <;> grind

include A A' in
theorem block_rev (P : L.S.Paired M.S) (j : Fin N) :
    block L e j = block M e j.rev := by
  have hl : (cell j).lo ∈ Icc (0:ℝ) 1 :=
    ⟨(cell j).first,(cell j).lt.le.trans (cell j).last⟩
  have hr : (cell j).hi ∈ Icc (0:ℝ) 1 :=
    ⟨(cell j).first.trans (cell j).lt.le,(cell j).last⟩
  rw [block,block,(reverse j).1,(reverse j).2,sub_eq_sub_iff_add_eq_add,
    opposite A A' P hl,add_comm,opposite A A' P hr]

theorem block_mem (hN : 0 < N) (j : Fin N) : A.J (block L e j) ∈ (grid hN).flat := by
  classical
  intro k
  refine ⟨if k = j then 1 else 0,?_⟩
  apply (ae_restrict_iff' (measurableSet_Ioc (a := (cell k).lo) (b := (cell k).hi))).mpr
  filter_upwards [block_value A j] with x hx hk
  change A.J (block L e j) x = if k = j then 1 else 0
  rw [hx,indicator_apply]
  have he : x ∈ (cell j).set ↔ k = j :=
    ⟨fun h => disjoint k j hk h,fun h => h ▸ hk⟩
  simp only [he]

omit [Fintype ι] in
theorem sum_read (R : ι → Pivot) (S : Finset ι) :
    ∀ᵐ x ∂Slide.segment, (∑ j ∈ S, R j) x = ∑ j ∈ S, R j x := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℝ 2 Slide.segment
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [ih,Lp.coeFn_add (R a) (∑ j ∈ S, R j)] with x h hx
    rw [hx,Pi.add_apply,h,Finset.sum_insert ha]

#print axioms block_rev
#print axioms block_mem
#print axioms sum_read

end UnitMesh

end NonLocalLib.Application.H7.Fifth
