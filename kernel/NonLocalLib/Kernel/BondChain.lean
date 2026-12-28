module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Short bonds along one translation direction
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.BondChain
open Finset

/-- On a chain avoiding the discarded bonds the truncated mean is
exactly the long difference quotient. -/
theorem clean {m : ℕ} {s : ℝ} (x w : ℕ → ℝ)
    (h : ∀ i < m, w i = (x (i+1) - x i)/s) :
    (∑ i ∈ range m, w i) / m = (x m - x 0)/((m:ℝ)*s) := by
  rw [sum_congr rfl (show ∀ i ∈ range m, w i = (x (i+1) - x i)/s from
    fun i hi => h i (mem_range.mp hi))]
  simp only [div_eq_mul_inv,← sum_mul,sum_range_sub,mul_inv_rev]
  ring

/-- A saturated one-dimensional bond cost. -/
def cap (s a : ℝ) : ℝ := min 1 (a^2/s)

theorem cap_nonneg (a : ℝ) {s : ℝ} (hs : 0 < s) : 0 ≤ cap s a :=
  le_min zero_le_one (by positivity)

/-- No sequence of many arbitrarily cheap increments can hide a nonzero
endpoint difference while the total physical length stays bounded. -/
theorem endpoint (m : ℕ) (x : ℕ → ℝ) {s : ℝ} (hs : 0 < s) :
    min 1 ((x m - x 0)^2) ≤ max 1 ((m:ℝ)*s) *
      ∑ i ∈ range m, cap s (x (i+1) - x i) := by
  let d := fun i : ℕ => x (i+1) - x i
  by_cases h : ∀ i ∈ range m, d i ^ 2 / s ≤ 1
  · have eq : ∑ i ∈ range m, cap s (x (i+1) - x i) =
        (∑ i ∈ range m, d i ^ 2) / s := by
      rw [div_eq_mul_inv,sum_mul]
      exact sum_congr rfl fun i hi => (min_eq_right (h i hi)).trans (div_eq_mul_inv _ _)
    rw [eq]
    refine (min_le_right _ _).trans ?_
    have a := sq_sum_le_card_mul_sum_sq (s := range m) (f := d)
    rw [card_range,show (∑ i ∈ range m, d i) = x m - x 0 from sum_range_sub x m] at a
    apply a.trans
    rw [← mul_div_assoc, le_div_iff₀ hs]
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sum_nonneg (fun _ _ => sq_nonneg _))
  · simp only [not_forall,not_le] at h
    obtain ⟨i,hi,H⟩ := h
    have a : 1 ≤ ∑ i ∈ range m, cap s (x (i+1) - x i) := by
      have one : cap s (x (i+1) - x i) = 1 := min_eq_left H.le
      exact one.ge.trans (single_le_sum (f := fun i => cap s (x (i+1) - x i))
        (fun j _ => cap_nonneg _ hs) hi)
    exact (min_le_left _ _).trans (one_le_mul_of_one_le_of_one_le (le_max_left _ _) a)

#print axioms clean
#print axioms cap_nonneg
#print axioms endpoint
end NonLocalLib.Kernel.BondChain
