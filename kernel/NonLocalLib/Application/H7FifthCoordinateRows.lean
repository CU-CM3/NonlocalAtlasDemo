module

public import NonLocalLib.Application.H7FifthL1

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Existence on the physical trial space for both time coefficients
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
variable {n : ℕ} {x : ℕ → X} {C : ℝ}


namespace TrialSpace
variable (D : TrialSpace Y i V) (J : Bounds a i B)

omit [FiniteDimensional ℝ Y] in
theorem physical_history (α : ℝ) (U : ℕ → Y) (j : ℕ) :
    history α (i ∘ (D.inject ∘ U)) j = D.embed (history α U j) := by
  simp only [history,Function.comp_apply,D.same,map_smul,map_add,map_sum]

omit [FiniteDimensional ℝ Y] in
theorem physical_rows {U : ℕ → Y} (h : D.weakRows a C α τ n U) :
    VariationalRows a i V C α τ n (D.inject ∘ U) := by
  refine ⟨fun _ _ => D.member _,?_⟩
  intro j hj y hy
  obtain ⟨z,rfl⟩ := LinearMap.mem_range.mp (D.spans.ge hy)
  rw [D.physical_history,Function.comp_apply,D.same,D.same,D.embed.inner_map_map,D.embed.inner_map_map]
  exact h j hj z

theorem physical_ritz {u : X} (U : ℕ → Y) (hi : U 0 = D.ritz J u) :
    ∀ y ∈ V, a ((D.inject ∘ U) 0) y = a u y := by
  intro y hy
  rw [Function.comp_apply,hi,D.ritz_member J u hy]

theorem physical_project {v : H} (U : ℕ → Y) (hi : U 0 = D.project v) :
    ∀ y ∈ V, ⟪i ((D.inject ∘ U) 0),i y⟫ = ⟪v,i y⟫ := by
  intro y hy
  obtain ⟨z,rfl⟩ := LinearMap.mem_range.mp (D.spans.ge hy)
  rw [Function.comp_apply,hi,D.same,D.same,D.embed.inner_map_map,D.project_eq]

include D J in
theorem both_solve (ht : 0 < τ) (hc : 0 < C) (n : ℕ) (α : ℝ) (v : H) (u : X) :
    (∃ U : ℕ → X, (∀ y ∈ V, a (U 0) y = a u y) ∧ VariationalRows a i V C α τ n U) ∧
    (∃ U : ℕ → X, (∀ y ∈ V, ⟪i (U 0),i y⟫ = ⟪v,i y⟫) ∧ VariationalRows a i V C α τ n U) := by
  obtain ⟨U,hi,hu,_⟩ := D.solve (w := D.ritz J u) J ht hc α n
  obtain ⟨W,hj,hw,_⟩ := D.solve (w := D.project v) J ht hc α n
  exact ⟨⟨_,D.physical_ritz J U hi,D.physical_rows hu⟩,
    ⟨_,D.physical_project W hj,D.physical_rows hw⟩⟩

#print axioms both_solve

end TrialSpace

end NonLocalLib.Application.H7.Fifth
