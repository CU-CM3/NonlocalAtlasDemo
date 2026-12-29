module

public import NonLocalLib.Application.H7FifthL1
public import NonLocalLib.Application.H7FirstScale
import Mathlib.Tactic.Abel

/-!
# H7 · The finite table of L1 weights

The table after (1.3) stops at N−1. Formula (4.6) uses two occurrences
of the final coefficient when n = N. Their contributions cancel for
any extension of the table. The residual below keeps the coefficients
of the current level, the stiffness and the projected load explicit.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Comparison

open NonLocalLib.Application.H7Continue (b)
open NonLocalLib.Application.H7.Fifth
open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {N n : ℕ} {w : ℕ → ℝ} {α τ : ℝ}

def finiteHistory (w : ℕ → ℝ) (U : ℕ → E) (n : ℕ) :=
  w n • U 0 + ∑ j ∈ Icc 1 n, (w (j-1)-w j) • U (n-j)

theorem last_entry (w : ℕ → ℝ) (U : ℕ → E) (n : ℕ) :
    finiteHistory w U (n+1) = w n • U 0 +
      ∑ j ∈ Icc 1 n, (w (j-1)-w j) • U (n+1-j) := by
  have h : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
    ext j
    simp only [mem_Icc,mem_insert]
    omega
  rw [finiteHistory,h,sum_insert (by simp),Nat.add_sub_cancel,Nat.sub_self,sub_smul]
  abel

theorem available_weights (hw : ∀ j < N, w j = b α j) (hn : n < N) (U : ℕ → E) :
    finiteHistory w U (n+1) = history α U (n+1) := by
  have he : Icc 1 n = Ico 1 (n+1) := by ext j; simp
  rw [last_entry,hw n hn,history_succ,he,sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [hw (1+j) (by omega),hw (1+j-1) (by omega),add_comm 1 j,
    Nat.add_sub_cancel,Nat.add_sub_add_right]

-- claim: H7-t4-1@1
/-- At every positive time level, including the last one, the residual of
(1.3) depends on the leading mass coefficient c. This identity also covers
nonzero projected forcing. It does not identify estimates for different c. -/
theorem finite_residual (hw : ∀ j < N, w j = b α j) (hn : n < N) (ht : 0 < τ)
    (U : ℕ → E) (A : E →ₗ[ℝ] E) (F : E) (c : ℝ) :
    (c • U (n+1) + τ^α • A (U (n+1)) = finiteHistory w U (n+1) + τ^α • F) ↔
    τ^α • (l1 α τ n U + A (U (n+1)) - F) = (b α 0-c) • U (n+1) := by
  have h := Real.rpow_pos_of_pos ht α
  rw [available_weights hw hn,l1,smul_sub,smul_add,smul_inv_smul₀ h.ne',
    increment_sum,sub_smul]
  rw [← sub_eq_zero,← sub_eq_zero (a := b α 0 • U (n+1) -
      history α U (n+1) + τ^α • A (U (n+1)) - τ^α • F)]
  abel_nf

-- claim: H7-t4-1@1
/-- The full normalization uses only the finite weights even at the last
time level. The coefficient of the projected load changes along with the
one multiplying the stiffness. -/
theorem finite_divided (hw : ∀ j < N, w j = b α j) (hn : n < N)
    (ha : 0 < α) (hb : α < 1) (ht : 0 < τ) (U : ℕ → E) (A : E →ₗ[ℝ] E) (F : E) :
    (U (n+1) + (τ^α/b α 0) • A (U (n+1)) =
      (b α 0)⁻¹ • finiteHistory w U (n+1) + (τ^α/b α 0) • F) ↔
    l1 α τ n U + A (U (n+1)) = F := by
  have h := Real.rpow_pos_of_pos ht α
  have e := finite_residual hw hn ht U A F (b α 0)
  rw [available_weights hw hn, normalized ha hb, sub_self,zero_smul,
    smul_eq_zero,or_iff_right h.ne',sub_eq_zero] at e
  rw [available_weights hw hn]
  exact e

#print axioms finite_divided
#print axioms last_entry
#print axioms available_weights
#print axioms finite_residual
end NonLocalLib.Application.H7.Comparison
