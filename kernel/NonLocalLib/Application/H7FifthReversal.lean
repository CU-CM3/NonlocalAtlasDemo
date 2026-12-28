module

public import NonLocalLib.Application.H7FifthBlocks

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · A single trial space for the forward and reversed interval readings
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

theorem express (hN : 0 < N) {u : H} (h : A.J u ∈ (grid hN).flat) :
    ∃ d : Fin N → ℝ, u = ∑ j, d j • block L e j := by
  classical
  let G := grid hN
  choose d hd using fun j => G.cellwise j h
  refine ⟨d,A.J.injective ?_⟩
  rw [map_sum]
  have hv (j : Fin N) : ∀ᵐ x ∂Slide.segment,
      A.J (d j • block L e j) x = (cell j).set.indicator (fun _ => d j) x := by
    rw [map_smul]
    filter_upwards [block_value A j,Lp.coeFn_smul (d j) (A.J (block L e j))] with x hx hs
    rw [hs,Pi.smul_apply,hx,smul_eq_mul]
    simp only [indicator_apply]
    split <;> simp
  apply Lp.ext
  filter_upwards [G.cover,ae_all_iff.mpr hv,ae_restrict_of_ae (ae_all_iff.mpr hd),
    sum_read (fun j => A.J (d j • block L e j)) Finset.univ] with x hx hs hc he
  obtain ⟨j,hj⟩ := hx
  rw [hc j hj,he,Finset.sum_eq_single j]
  · rw [hs,indicator_of_mem (show x ∈ (cell j).set from hj)]
  · intro k _ hk
    rw [hs,indicator_of_notMem (fun hm => hk (disjoint k j hm hj))]
  · simp

theorem reflect_flat (P : L.S.Paired M.S) (hN : 0 < N) {u : H}
    (hu : A.J u ∈ (grid hN).flat) : A'.J u ∈ (grid hN).flat := by
  obtain ⟨d,rfl⟩ := express A hN hu
  rw [map_sum]
  apply Submodule.sum_mem
  intro j _
  rw [map_smul,block_rev A A' P]
  exact Submodule.smul_mem _ _ (block_mem _ _ _)

-- claim: H7-t4-1@1
/-- The uniform trial space serves both the weak problem and its dual.
There is no compatibility hypothesis on a second mesh. -/
theorem dual_trial (P : L.S.Paired M.S) (hN : 0 < N) (hs : ∀ v, M.d v = - L.d v) :
    (grid hN).Trial A' (elements (grid hN) A) := by
  intro v
  rw [hs,map_neg,Submodule.neg_mem_iff]
  exact ⟨reflect_flat A A' P hN,reflect_flat A' A P.symm hN⟩

#print axioms dual_trial

end UnitMesh

end NonLocalLib.Application.H7.Fifth
