module

public import NonLocalLib.Application.H7FifthAccretive

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Existence and uniqueness of the finite history recurrence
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

variable {V : ℕ → E}

theorem history_congr (α : ℝ) (h : ∀ j ≤ k, U j = V j) :
    history α U (k+1) = history α V (k+1) := by
  rw [history_succ,history_succ,h 0 (Nat.zero_le _)]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [h (k-j) (Nat.sub_le _ _)]

theorem Rows.unique [FiniteDimensional ℝ E] (hu : Rows C α τ n A U)
    (hv : Rows C α τ n A V) (h : Accretive A) (ht : 0 < τ) (hc : 0 < C)
    (hi : U 0 = V 0) : ∀ j ≤ n, U j = V j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    rcases j with _|k
    · exact hi
    apply (h.bijective (rpow_pos_of_pos ht α).le hc).1
    rw [stepOp_value,stepOp_value,hu k hj,hv k hj]
    exact history_congr α fun l hl => ih l (Nat.lt_succ_of_le hl) (by omega)

theorem Accretive.evolution [FiniteDimensional ℝ E] (h : Accretive A)
    (ht : 0 < τ) (hc : 0 < C) (α : ℝ) (w : E) (n : ℕ) :
    ∃ U : ℕ → E, U 0 = w ∧ Rows C α τ n A U := by
  induction n with
  | zero => exact ⟨fun _ => w,rfl,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  | succ n ih =>
    obtain ⟨U,h₀,hu⟩ := ih
    obtain ⟨y,hy⟩ := (h.bijective (rpow_pos_of_pos ht α).le hc).2 (history α U (n+1))
    let V := Function.update U (n+1) y
    have he (j) (hj : j ≤ n) : V j = U j := Function.update_of_ne (by omega) _ _
    refine ⟨V,(he 0 (Nat.zero_le _)).trans h₀,?_⟩
    intro k hk
    rw [history_congr α (fun j hj => he j (by omega))]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl|hl
    · rw [show V (k+1) = y from Function.update_self _ _ _]
      exact hy
    rw [he _ hl]
    exact hu k hl

#print axioms Rows.unique
#print axioms Accretive.evolution

end NonLocalLib.Application.H7.Fifth
