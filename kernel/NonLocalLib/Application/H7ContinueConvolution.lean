module

public import NonLocalLib.Application.H7ContinueResidual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Prefix sums and time-weighted residuals

These estimates are independent of both the time horizon and the
eigenvalue. Only the first decrement of the exact solution occurs.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7Continue
open Real Finset

variable {α q : ℝ} {N n i : ℕ} {u : ℝ → ℝ}

theorem triangular (f : ℕ → ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ range (n+1), ∑ i ∈ range (k+1), f (k-i) i) =
      ∑ i ∈ range (n+1), ∑ j ∈ range (n-i+1), f j i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun i => ∑ j ∈ range (n+1-i+1), f j i),
      sum_range_succ (fun i => f (n+1-i) i)]
    have he (i : ℕ) (hi : i ∈ range (n+1)) :
        (∑ j ∈ range (n+1-i+1), f j i) =
          (∑ j ∈ range (n-i+1), f j i) + f (n+1-i) i := by
      have hi' := mem_range.mp hi
      rw [show n+1-i = n-i+1 by omega, sum_range_succ]
    rw [sum_congr rfl he, sum_add_distrib, Nat.sub_self]
    simp only [Nat.zero_add, sum_range_one, add_assoc]

theorem reflect (f : ℕ → ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range (n+1), f (n-i) i) = ∑ i ∈ range (n+1), f i (n-i) := by
  rw [← sum_range_reflect (fun i => f (n-i) i) (n+1), Nat.succ_sub_one]
  exact sum_congr rfl fun i hi => by rw [Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp hi))]

theorem sum_L1 (v : ℕ → ℝ) (α : ℝ) (n : ℕ) :
    (∑ j ∈ range (n+1), L1 α v j) =
      ∑ i ∈ range (n+1), W α (n-i) * (v (i+1)-v 0) := by
  have he (j : ℕ) : L1 α v j =
      ∑ i ∈ range (j+1), W α i * (v (j-i+1)-v (j-i)) :=
    reflect (fun k i => W α k * (v (i+1)-v i)) j
  simp_rw [he]
  rw [triangular (fun j i => W α i * (v (j+1)-v j)),
    reflect (fun k i => W α k * (v (i+1) - v 0))]
  exact sum_congr rfl fun i _ => by rw [← Finset.mul_sum, sum_range_sub]

theorem Shape.cost_weighted (h : Shape u N) (hi : i < N) :
    ((i:ℝ)+1) * cost u i ≤ 2 * cost u 0 := by
  have hi' : (i:ℝ)+1 ≤ N := by exact_mod_cast hi
  have hh := sum_le_sum (s := range (i+1)) fun j hj =>
    h.cost_decreasing (Nat.le_of_lt_succ (mem_range.mp hj)) hi'
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_succ] at hh
  exact hh.trans (h.total hi')

theorem Mode.residual_sum (h : Mode α q N u) (ha : 0 < α) (ha' : α < 1)
    (hq : 0 ≤ q) (h₀ : 0 ≤ u 0) (hn : n < N) :
    (∑ j ∈ range (n+1), residual α q u j) ≤ 2 * W α 0 * cost u 0 := by
  have hs := h.shape ha ha' hq h₀ (by positivity)
  have he := sum_le_sum (s := range (n+1)) fun i hi =>
    (h.residual_bounds ha ha' hq h₀ ((mem_range.mp hi).trans_le hn)).2
  rw [triangular (fun j i => D α j * cost u i)] at he
  apply he.trans
  calc
    _ ≤ ∑ i ∈ range (n+1), W α 0 * cost u i := by
      refine sum_le_sum fun i hi => ?_
      rw [← sum_mul]
      have hi' : (i:ℝ) + 1 ≤ N := by exact_mod_cast (mem_range.mp hi).trans_le hn
      exact mul_le_mul_of_nonneg_right (sum_D ha ha' _) (hs.cost_nonneg hi')
    _ ≤ _ := by
      rw [← Finset.mul_sum, show 2 * W α 0 * cost u 0 = W α 0 * (2*cost u 0) by ring]
      exact mul_le_mul_of_nonneg_left (hs.total (by exact_mod_cast hn)) (pos_W ha ha' _).le

theorem Mode.residual_weighted (h : Mode α q N u) (ha : 0 < α) (ha' : α < 1)
    (hq : 0 ≤ q) (h₀ : 0 ≤ u 0) (hn : n < N) :
    ((n:ℝ)+1) * residual α q u n ≤ 4 * W α 0 * cost u 0 := by
  have hs := h.shape ha ha' hq h₀ (by positivity)
  have ht : (n:ℝ)+1 ≤ N := by exact_mod_cast hn
  have hbound (i : ℕ) (hi : i ∈ range (n+1)) :
      ((n:ℝ)+1) * (D α (n-i) * cost u i) ≤
        W α 0 * cost u i + D α (n-i) * (2*cost u 0) := by
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    have hle := hi'.trans_lt hn
    have hh := mul_le_mul_of_nonneg_right (weighted_D ha ha' (n-i))
      (hs.cost_nonneg (by exact_mod_cast hle : (i:ℝ)+1 ≤ N))
    rw [Nat.cast_sub hi'] at hh
    linarith only [hh, mul_le_mul_of_nonneg_left (hs.cost_weighted hle)
      (D_nonneg ha ha' (n-i))]
  apply (mul_le_mul_of_nonneg_left (h.residual_bounds ha ha' hq h₀ hn).2
    (by positivity : (0:ℝ) ≤ (n:ℝ)+1)).trans
  rw [Finset.mul_sum]
  apply (sum_le_sum hbound).trans
  rw [sum_add_distrib, ← Finset.mul_sum, ← sum_mul]
  have hd := sum_range_reflect (D α) (n+1)
  rw [Nat.succ_sub_one] at hd
  rw [hd]
  have hc := hs.cost_nonneg (j := 0) (by push_cast; linarith)
  linarith only [mul_le_mul_of_nonneg_left (hs.total ht) (pos_W ha ha' 0).le,
    mul_le_mul_of_nonneg_right (sum_D ha ha' n) (show 0 ≤ 2 * cost u 0 by positivity)]

#print axioms Mode.residual_weighted

end NonLocalLib.Application.H7Continue
