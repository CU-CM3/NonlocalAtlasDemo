module

public import NonLocalLib.Kernel.MemoryStep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positive inverses of monotone memory differences

The row numbered m acts on the first m increments, with earlier intervals
indexed first. The coefficient p j acts on the difference at time j+1.
We construct a nonnegative inverse row by induction. No closed form or
uniform step size is required.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.ComplementaryWeights
open Finset MemoryStep

structure Row (A : ℕ → ℕ → ℝ) (n : ℕ) (p : ℕ → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ p j
  above : ∀ j ≥ n, p j = 0
  recover : ∀ v : ℕ → ℝ,
    (∑ j ∈ range n, p j * difference (A (j+1)) v (j+1)) = v n - v 0

variable {A : ℕ → ℕ → ℝ} {p : ℕ → ℝ} {n m : ℕ}

theorem Row.extend (h : Row A n p) (hm : n ≤ m) (v : ℕ → ℝ) :
    (∑ j ∈ range m, p j * difference (A (j+1)) v (j+1)) = v n - v 0 := by
  rw [← h.recover v]
  symm
  refine sum_subset (range_mono hm) (fun i _ hi => ?_)
  rw [h.above i (le_of_not_gt (fun h => hi (mem_range.mpr h))), zero_mul]

theorem split (a v : ℕ → ℝ) (n : ℕ) :
    difference a v (n+1) + ∑ i ∈ range n, (a (i+1) - a i) * (v (i+1) - v 0) =
      a n * (v (n+1) - v 0) := by
  rw [rearrange, add_assoc, ← sum_add_distrib]
  have he : (∑ i ∈ range n, ((a (i+1) - a i) * (v (n+1) - v (i+1)) +
      (a (i+1) - a i) * (v (i+1) - v 0))) =
      (∑ i ∈ range n, (a (i+1) - a i)) * (v (n+1) - v 0) := by
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [he, sum_range_sub]
  ring

/-- The complement exists for every horizon for which the leading
coefficients are positive and each row is nondecreasing. -/
theorem exists_row (A : ℕ → ℕ → ℝ) (n : ℕ)
    (hd : ∀ i < n, 0 < A (i+1) i)
    (ha : ∀ i < n, ∀ j < i, A (i+1) j ≤ A (i+1) (j+1)) :
    ∃ p, Row A n p := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      exact ⟨fun _ => 0, fun _ => le_rfl, fun _ _ => rfl, fun _ => by simp⟩
    | succ n =>
      have hprev (i : ℕ) : ∃ p, i < n → Row A (i+1) p := by
        by_cases hi : i < n
        · have hl := Nat.succ_lt_succ hi
          obtain ⟨p, hp⟩ := ih (i+1) hl (fun j hj => hd j (hj.trans hl))
            (fun j hj => ha j (hj.trans hl))
          exact ⟨p, fun _ => hp⟩
        · exact ⟨fun _ => 0, fun h => (hi h).elim⟩
      choose P hP using hprev
      let a := A (n+1)
      let w := fun i => a (i+1) - a i
      have hp : 0 < a n := hd n (Nat.lt_succ_self n)
      have hw (i : ℕ) (hi : i ∈ range n) : 0 ≤ w i :=
        sub_nonneg.mpr (ha n (Nat.lt_succ_self _) i (mem_range.mp hi))
      let p := fun j => (a n)⁻¹ * ((if j = n then 1 else 0) +
        ∑ i ∈ range n, w i * P i j)
      refine ⟨p, ?_, ?_, ?_⟩
      · intro j
        apply mul_nonneg (inv_nonneg.mpr hp.le)
        refine add_nonneg (by split <;> simp) (sum_nonneg fun i hi => ?_)
        exact mul_nonneg (hw i hi) ((hP i (mem_range.mp hi)).nonneg j)
      · intro j hj
        have hne : j ≠ n := by omega
        have he (i) (hi : i ∈ range n) : w i * P i j = 0 :=
          mul_eq_zero_of_right _ ((hP i (mem_range.mp hi)).above j
            (by have := mem_range.mp hi; omega))
        simp [p, hne, sum_eq_zero he]
      · intro v
        let D := fun j => difference (A (j+1)) v (j+1)
        have he : (∑ j ∈ range (n+1), (∑ i ∈ range n, w i * P i j) * D j) =
            ∑ i ∈ range n, w i * (v (i+1) - v 0) := by
          simp_rw [sum_mul]
          rw [sum_comm]
          refine sum_congr rfl fun i hi => ?_
          simp_rw [mul_assoc, ← mul_sum]
          exact congrArg (w i * ·) ((hP i (mem_range.mp hi)).extend
            (Nat.succ_le_succ (mem_range.mp hi).le) v)
        change (∑ j ∈ range (n+1), p j * D j) = _
        unfold p
        simp_rw [mul_assoc (a n)⁻¹, add_mul, ← mul_sum]
        rw [sum_add_distrib, he]
        simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_range, Nat.lt_succ_self, ite_true]
        change (a n)⁻¹ * (difference a v (n+1) +
          ∑ i ∈ range n, (a (i+1) - a i) * (v (i+1) - v 0)) = _
        rw [split, inv_mul_cancel_left₀ hp.ne']

/-- Applying the inverse to a single unit increment recovers every
column relation for the complementary kernels. -/
theorem Row.column (h : Row A n p) (k : ℕ) (hk : k < n) :
    (∑ j ∈ range n, p j * (if k ≤ j then A (j+1) k else 0)) = 1 := by
  let v := fun i : ℕ => if k < i then (1:ℝ) else 0
  have hd (i : ℕ) : v (i+1) - v i = if i = k then 1 else 0 := by
    unfold v
    split_ifs <;> norm_num <;> omega
  have hD (j : ℕ) : difference (A (j+1)) v (j+1) = if k ≤ j then A (j+1) k else 0 := by
    simp [difference, hd, mul_ite]
  have he := h.recover v
  simp_rw [hD] at he
  simpa [v, hk] using he

theorem Row.compare (h : Row A n p) (v g : ℕ → ℝ)
    (he : ∀ j < n, difference (A (j+1)) v (j+1) ≤ g (j+1)) :
    v n ≤ v 0 + ∑ j ∈ range n, p j * g (j+1) := by
  rw [← sub_le_iff_le_add', ← h.recover]
  exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (he j (mem_range.mp hj)) (h.nonneg j)

end NonLocalLib.Kernel.ComplementaryWeights
