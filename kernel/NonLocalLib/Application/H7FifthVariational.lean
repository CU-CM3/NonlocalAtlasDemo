module

public import NonLocalLib.Application.H7FifthElements

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · The time equations and both projections in the original energy space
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


/-- Homogeneous history system in the actual trial subspace. The leading
coefficient is a parameter, so the equation does not select a convention. -/
structure VariationalRows (a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (i : X →ₗ[ℝ] H)
    (V : Submodule ℝ X) (C α τ : ℝ) (n : ℕ) (x : ℕ → X) : Prop where
  member : ∀ j ≤ n, x j ∈ V
  equation : ∀ j < n, ∀ y ∈ V, C*⟪i (x (j+1)),i y⟫ + τ^α * a (x (j+1)) y =
    ⟪history α (i ∘ x) (j+1),i y⟫

namespace TrialSpace
variable (D : TrialSpace Y i V)

def coordinates (x : ℕ → X) (j : ℕ) := D.project (i (x j))

theorem recover_trial {u : X} (h : u ∈ V) : D.inject (D.project (i u)) = u := by
  obtain ⟨v,rfl⟩ := LinearMap.mem_range.mp (D.spans.ge h)
  rw [D.same,D.project_embed]

theorem recover_pivot {u : X} (h : u ∈ V) : D.embed (D.project (i u)) = i u := by
  rw [← D.same,D.recover_trial h]

theorem history_project (α : ℝ) (x : ℕ → X) (j : ℕ) :
    history α (D.coordinates x) j = D.project (history α (i ∘ x) j) := by
  simp only [coordinates,history,Function.comp_apply,map_add,map_smul,map_sum]

theorem projected_rows (h : VariationalRows a i V C α τ n x) :
    D.weakRows a C α τ n (D.coordinates x) := by
  intro j hj y
  have hh := h.member (j+1) hj
  rw [D.history_project,D.project_eq,coordinates,D.recover_trial hh,
    ← D.embed.inner_map_map,D.recover_pivot hh,← D.same]
  exact h.equation j hj _ (D.member _)

theorem projected_ritz (J : Bounds a i B) (h : VariationalRows a i V C α τ n x) {u : X}
    (he : ∀ y ∈ V, a (x 0) y = a u y) :
    D.coordinates x 0 = D.ritz J u := by
  symm
  apply D.ritz_unique
  intro y hy
  rw [coordinates,D.recover_trial (h.member 0 (Nat.zero_le _))]
  exact he _ hy

theorem projected_pivot {v : H} (he : ∀ y ∈ V, ⟪i (x 0),i y⟫ = ⟪v,i y⟫) :
    D.coordinates x 0 = D.project v := by
  apply ext_inner_right ℝ
  intro y
  rw [coordinates,D.project_eq,D.project_eq,← D.same]
  exact he _ (D.member _)

#print axioms projected_rows
#print axioms projected_ritz
#print axioms projected_pivot

end TrialSpace

end NonLocalLib.Application.H7.Fifth
