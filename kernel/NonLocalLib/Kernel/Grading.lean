module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Graded extension meshes

The singular vertical derivative is estimated by summing a power over
layers. A logarithmic truncation height then balances the exponential
tail with the algebraic cost of the finite-dimensional approximation.
-/

public section

namespace NonLocalLib.Kernel.Grading

/-- Sum the layer contributions when p = γ(1−α) ≥ 3. Index k = 0 denotes
the bottom layer. The same proof allows an estimate with a larger constant
on this exceptional layer by enlarging C to a common upper bound. -/
theorem layer_sum {M : ℕ} (hM : 0 < M) {C p : ℝ} (hC : 0 ≤ C) (hp : 3 ≤ p)
    (cost : ℕ → ℝ) (bound : ∀ k < M,
      cost k ≤ C * ((k : ℝ) + 1) ^ (p - 3) / (M : ℝ) ^ p) :
    ∑ k ∈ Finset.range M, cost k ≤ C / (M : ℝ) ^ 2 := by
  have m : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have a (k : ℕ) (hk : k ∈ Finset.range M) :
      cost k ≤ C * (M : ℝ) ^ (p - 3) / (M : ℝ) ^ p := by
    have lt := Finset.mem_range.mp hk
    have le : (k : ℝ) + 1 ≤ M := by exact_mod_cast Nat.succ_le_of_lt lt
    refine (bound k lt).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ?_ le (sub_nonneg.mpr hp)) hC)
      (Real.rpow_nonneg m.le _))
    exact add_nonneg (Nat.cast_nonneg _) zero_le_one
  refine (Finset.sum_le_sum a).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Real.rpow_sub m,
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have den := (Real.rpow_pos_of_pos m p).ne'
  field_simp

/-- An upper bound for the cell count gives the direction needed to
replace the inverse number of vertical layers by a node-count rate. -/
theorem inverse_layers {M N D : ℝ} {n : ℕ} (m : 0 < M) (hn : 0 < N) (hd : 0 ≤ D)
    (count : N ≤ (D * M) ^ (n + 1)) :
    M⁻¹ ≤ D * N ^ (-((n : ℝ) + 1)⁻¹) := by
  have e : 0 < (n : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  have bound := Real.rpow_le_rpow hn.le count (inv_nonneg.mpr e.le)
  rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one,
    Real.rpow_rpow_inv (mul_nonneg hd m.le) e.ne'] at bound
  rw [Real.rpow_neg hn.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hn _),
    inv_mul_le_iff₀ m, mul_comm M D]
  exact bound

/-- If Y is logarithmic with a large enough lower multiplier then the
truncation term is absorbed into the algebraic-logarithmic error. The lower
multiplier depends on the exponential decay rate. -/
theorem log_balance {N Y L rate r s A B F : ℝ} (hn : 0 < N) (large : 1 ≤ Real.log N)
    (hy : 0 ≤ Y) (hl : 0 ≤ L) (hs : 0 ≤ s)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hf : 0 ≤ F)
    (lower : r * Real.log N ≤ rate * Y) (upper : Y ≤ L * Real.log N) :
    A * Real.exp (-rate * Y) * F + B * Y ^ s * N ^ (-r) * F ≤
      (A + B * L ^ s) * (Real.log N) ^ s * N ^ (-r) * F := by
  have hp := Real.rpow_nonneg hn.le (-r)
  have hlog : 0 ≤ Real.log N := zero_le_one.trans large
  have small : Real.exp (-rate * Y) ≤ N ^ (-r) := by
    rw [Real.rpow_def_of_pos hn, Real.exp_le_exp]
    linarith only [lower]
  have top := Real.rpow_le_rpow hy upper hs
  rw [Real.mul_rpow hl hlog] at top
  have bottom : Real.exp (-rate * Y) ≤ (Real.log N) ^ s * N ^ (-r) :=
    small.trans (le_mul_of_one_le_left hp (Real.one_le_rpow large hs))
  refine (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bottom ha) hf)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left top hb) hp) hf)).trans (le_of_eq ?_)
  ring

end NonLocalLib.Kernel.Grading
