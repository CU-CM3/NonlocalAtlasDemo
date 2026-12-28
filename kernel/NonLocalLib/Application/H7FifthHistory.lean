module

public import NonLocalLib.Application.H7ContinueMeshSteps

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · The two forms of the history in equations (1.3) and (4.6)
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open NonLocalLib.Application.H7Continue
open Real Filter Topology Set
open scoped RealInnerProductSpace
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {α τ t s r p C D : ℝ} {n k m : ℕ}
  {A : E →ₗ[ℝ] E} {w x y : E} {U : ℕ → E}

/-- The right hand side displayed in (4.6) for zero forcing and step n. -/
def history (α : ℝ) (U : ℕ → E) (n : ℕ) :=
  b α n • U 0 + ∑ j ∈ Finset.range n, (b α j-b α (j+1)) • U (n-j-1)

theorem history_succ (α : ℝ) (U : ℕ → E) (n : ℕ) :
    history α U (n+1) = b α n • U 0 +
      ∑ j ∈ Finset.range n, (b α j-b α (j+1)) • U (n-j) := by
  rw [history,Finset.sum_range_succ,show n+1-n-1 = 0 by omega,add_comm _ (_ • U 0),
    ← add_assoc,← add_smul,add_sub_cancel]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [show n+1-j-1 = n-j by omega]

theorem history_constant (α : ℝ) (x : E) (n : ℕ) :
    history α (fun _ => x) n = b α 0 • x := by
  rw [history,← Finset.sum_smul,Finset.sum_range_sub',← add_smul,add_sub_cancel]

/-- The leading coefficient is displayed explicitly so both readings can be tested. -/
def Rows (a α τ : ℝ) (N : ℕ) (A : E →ₗ[ℝ] E) (U : ℕ → E) : Prop :=
  ∀ k < N, a • U (k+1) + τ^α • A (U (k+1)) = history α U (k+1)

theorem rows_L1 : Rows (b α 0) α τ n A U ↔ L1Equation α τ n A U := by
  unfold Rows L1Equation
  simp only [history_succ]

theorem rows_first (h : Rows C α τ n A U) (hn : 1 ≤ n) :
    C • U 1 + τ^α • A (U 1) = b α 0 • U 0 := by
  simpa only [history_succ,Finset.range_zero,Finset.sum_empty,add_zero] using h 0 hn

theorem rows_second (h : Rows C α τ n A U) (hn : 2 ≤ n) :
    C • U 2 + τ^α • A (U 2) = b α 1 • U 0 + (b α 0-b α 1) • U 1 := by
  simpa only [history_succ,Finset.range_one,Finset.sum_singleton,Nat.sub_zero] using h 1 hn

#print axioms history_succ
#print axioms rows_L1

end NonLocalLib.Application.H7.Fifth
