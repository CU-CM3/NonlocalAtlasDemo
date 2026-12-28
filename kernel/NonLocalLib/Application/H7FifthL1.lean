module

public import NonLocalLib.Application.H7FifthUniform
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · History rows are precisely the L1 sum of backward increments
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


/-- The integral of the piecewise constant time derivative in (1.3),
written as a sum of weighted backward increments. -/
def l1 (α τ : ℝ) (j : ℕ) (u : ℕ → H) :=
  (τ^α)⁻¹ • ∑ k ∈ Finset.range (j+1), b α k • (u (j+1-k)-u (j-k))

theorem increment_sum (α : ℝ) (j : ℕ) (u : ℕ → H) :
    (∑ k ∈ Finset.range (j+1), b α k • (u (j+1-k)-u (j-k))) =
      b α 0 • u (j+1) - history α u (j+1) := by
  simp only [smul_sub,Finset.sum_sub_distrib]
  rw [Finset.sum_range_succ' (fun k => b α k • u (j+1-k)),
    Finset.sum_range_succ (fun k => b α k • u (j-k)),history_succ]
  simp only [Nat.sub_zero,Nat.sub_self,Nat.succ_sub_succ_eq_sub,sub_smul,Finset.sum_sub_distrib]
  abel

/-- Real Galerkin equations on the interval for the L1 derivative. -/
structure L1Rows (a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (i : X →ₗ[ℝ] H)
    (V : Submodule ℝ X) (α τ : ℝ) (n : ℕ) (u : ℕ → X) : Prop where
  member : ∀ j ≤ n, u j ∈ V
  tested : ∀ j < n, ∀ y ∈ V, ⟪l1 α τ j (i ∘ u),i y⟫ + a (u (j+1)) y = 0

theorem increment_iff (ht : 0 < τ) (j : ℕ) (u : ℕ → X) (y : X) :
    ⟪l1 α τ j (i ∘ u),i y⟫ + a (u (j+1)) y = 0 ↔
      b α 0*⟪i (u (j+1)),i y⟫ + τ^α * a (u (j+1)) y =
        ⟪history α (i ∘ u) (j+1),i y⟫ := by
  rw [l1,increment_sum,real_inner_smul_left,inner_sub_left,real_inner_smul_left,
    Function.comp_apply,← mul_eq_zero_iff_left (Real.rpow_pos_of_pos ht α).ne',mul_add,
    mul_inv_cancel_left₀ (Real.rpow_pos_of_pos ht α).ne']
  constructor <;> intro h <;> linarith only [h]

theorem rows_equivalent (ht : 0 < τ) :
    L1Rows a i V α τ n x ↔ VariationalRows a i V (b α 0) α τ n x := by
  constructor
  · intro h
    exact ⟨h.member,fun j hj y hy => (increment_iff ht j x y).mp (h.tested j hj y hy)⟩
  intro h
  exact ⟨h.member,fun j hj y hy => (increment_iff ht j x y).mpr (h.equation j hj y hy)⟩

#print axioms rows_equivalent

end NonLocalLib.Application.H7.Fifth
