module

public import NonLocalLib.Application.H7FifthMemory
public import NonLocalLib.Application.H7FifthTrial

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Uniform history estimates and propagation of the discrete strong load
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

def amplification (C α : ℝ) := max 1 (b α 0 / C)
theorem amplification_one (C α : ℝ) : 1 ≤ amplification C α := le_max_left _ _
theorem amplification_bound (hc : 0 < C) (α : ℝ) : b α 0 ≤ C * amplification C α := by
  rw [mul_comm]
  exact (div_le_iff₀ hc).mp (le_max_right _ _)

theorem Rows.amplify (u : Rows C α τ n A U) (h : Accretive A) (ha : 0 < α)
    (ha' : α < 1) (ht : 0 < τ) (hc : 0 < C) :
    ∀ j ≤ n, ‖U j‖ ≤ amplification C α ^ j * ‖U 0‖ := by
  have ho := amplification_one C α
  have hp : 0 < amplification C α := zero_lt_one.trans_le ho
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    rcases j with _|k
    · rw [pow_zero,one_mul]
    have hh : ∀ l < k+1, ‖U l‖ ≤ amplification C α ^ k * ‖U 0‖ := by
      intro l hl
      exact (ih l hl (by omega)).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ ho (Nat.le_of_lt_succ hl)) (norm_nonneg _))
    apply (mul_le_mul_iff_right₀ hc).mp
    have hs := h.bound (C := C) (rpow_pos_of_pos ht α).le (U (k+1))
    rw [stepOp_value,u k hj] at hs
    refine (hs.trans (history_bound ha ha' hh (Nat.succ_pos _))).trans ?_
    rw [pow_succ']
    have he := mul_le_mul_of_nonneg_right (amplification_bound hc α)
      (show 0 ≤ amplification C α ^ k * ‖U 0‖ by positivity)
    simpa only [mul_assoc] using he

theorem Rows.apply_operator (u : Rows C α τ n A U) :
    Rows C α τ n A (fun k => A (U k)) := by
  intro k hk
  simpa only [map_add,map_smul,history,map_sum] using congrArg A (u k hk)

theorem amplification_l1 (ha : 0 < α) (ha' : α < 1) : amplification (b α 0) α = 1 := by
  rw [amplification,div_self (weight_pos ha ha' 0).ne',max_self]

theorem l1_stability (u : L1Equation α τ n A U) (h : Accretive A)
    (ha : 0 < α) (ha' : α < 1) (ht : 0 < τ) (hj : k ≤ n) :
    ‖U k‖ ≤ ‖U 0‖ ∧ ‖A (U k)‖ ≤ ‖A (U 0)‖ := by
  have v := rows_L1.mpr u
  have hc := weight_pos ha ha' 0
  simpa only [amplification_l1 ha ha',one_pow,one_mul] using
    And.intro (v.amplify h ha ha' ht hc k hj) (v.apply_operator.amplify h ha ha' ht hc k hj)

#print axioms Rows.amplify
#print axioms Rows.apply_operator
#print axioms l1_stability

end NonLocalLib.Application.H7.Fifth
