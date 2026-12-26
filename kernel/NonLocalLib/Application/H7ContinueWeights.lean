module

public import NonLocalLib.Application.H7ContinueScalar
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Unit-grid L1 coefficients and the endpoint defect

The paper's coefficients bⱼ are the masses Wⱼ below divided by
Gamma(1−α). The difference Dⱼ between Wⱼ and the oldest endpoint
of the kernel has a finite sum uniform in the number of steps.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7Continue
open Real Finset Set

variable {α x : ℝ} {n : ℕ}

def W (α : ℝ) (n : ℕ) := (((n:ℝ)+1)^(1-α) - (n:ℝ)^(1-α)) / (1-α)

def D (α : ℝ) (n : ℕ) := W α n - ((n:ℝ)+1)^(-α)

theorem first_W (ha' : α < 1) : W α 0 = 1 / (1-α) := by
  simp [W, zero_rpow (sub_pos.mpr ha').ne']

theorem W_mean (ha' : α < 1) (n : ℕ) :
    ∃ s ∈ Ioo (n:ℝ) (n+1), W α n = s^(-α) := by
  let f := fun x : ℝ => x^(1-α)
  let g := fun x : ℝ => (1-α) * x^(-α)
  have hc : ContinuousOn f (Icc (n:ℝ) (n+1)) :=
    continuousOn_id.rpow_const (fun _ _ => Or.inr (sub_pos.mpr ha').le)
  have hd (x : ℝ) (hx : x ∈ Ioo (n:ℝ) (n+1)) : HasDerivAt f (g x) x := by
    have hp := lt_of_le_of_lt (Nat.cast_nonneg n) hx.1
    have hh := hasDerivAt_rpow_const (p := 1-α) (Or.inl hp.ne')
    rw [show (1:ℝ)-α-1 = -α by ring] at hh
    exact hh
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope f g (by linarith) hc hd
  unfold f g at he
  rw [add_sub_cancel_left, div_one] at he
  refine ⟨s,hs,?_⟩
  rw [W, ← he, mul_div_cancel_left₀ _ (sub_pos.mpr ha').ne']

theorem lower_W (ha : 0 < α) (ha' : α < 1) (n : ℕ) :
    ((n:ℝ)+1)^(-α) ≤ W α n := by
  obtain ⟨s,hs,he⟩ := W_mean ha' n
  rw [he]
  exact rpow_le_rpow_of_nonpos ((Nat.cast_nonneg n).trans_lt hs.1) hs.2.le
    (neg_nonpos.mpr ha.le)

theorem upper_W (ha : 0 < α) (ha' : α < 1) (hn : 0 < n) :
    W α n ≤ (n:ℝ)^(-α) := by
  obtain ⟨s,hs,he⟩ := W_mean ha' n
  rw [he]
  exact rpow_le_rpow_of_nonpos (by positivity) hs.1.le (neg_nonpos.mpr ha.le)

theorem pos_W (ha : 0 < α) (ha' : α < 1) (n : ℕ) : 0 < W α n :=
  (rpow_pos_of_pos (by positivity) _).trans_le (lower_W ha ha' n)

theorem anti_W (ha : 0 < α) (ha' : α < 1) : Antitone (W α) := by
  apply antitone_nat_of_succ_le
  intro n
  have hu := upper_W ha ha' (Nat.succ_pos n)
  rw [Nat.cast_succ] at hu
  exact hu.trans (lower_W ha ha' n)

theorem W_power (ha' : α < 1) (hx : 0 ≤ x) : x^(1-α) = x * x^(-α) := by
  rcases hx.eq_or_lt with rfl | hp
  · rw [zero_rpow (sub_pos.mpr ha').ne', zero_mul]
  · rw [sub_eq_add_neg, rpow_add hp, rpow_one]

theorem weighted_W (ha : 0 < α) (ha' : α < 1) (n : ℕ) :
    (n:ℝ) * W α n ≤ (n:ℝ)^(1-α) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [zero_rpow (sub_pos.mpr ha').ne']
  rw [W_power ha' (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (upper_W ha ha' hn) (Nat.cast_nonneg _)

/-- The commutator with multiplication by the time index. -/
theorem commutator_W (ha : 0 < α) (ha' : α < 1) (n : ℕ) :
    ((n:ℝ)+1) * (W α n-W α (n+1)) ≤ 2 * W α n := by
  have hp := (weighted_W ha ha' n).trans
    (rpow_le_rpow (by positivity) (show (n:ℝ) ≤ ↑(n+1:ℕ)+1 by push_cast; linarith)
      (sub_nonneg.mpr ha'.le))
  rw [W_power ha' (by positivity : (0:ℝ) ≤ ↑(n+1:ℕ)+1)] at hp
  have he := hp.trans (mul_le_mul_of_nonneg_left (lower_W ha ha' _) (by positivity))
  rw [Nat.cast_succ] at he
  linarith only [he, anti_W ha ha' (Nat.le_succ n)]

theorem D_nonneg (ha : 0 < α) (ha' : α < 1) (n : ℕ) : 0 ≤ D α n :=
  sub_nonneg.mpr (lower_W ha ha' n)

theorem weighted_D (ha : 0 < α) (ha' : α < 1) (n : ℕ) :
    (n:ℝ) * D α n ≤ W α 0 := by
  have hp := (weighted_W ha ha' n).trans
    (rpow_le_rpow (by positivity) (show (n:ℝ) ≤ (n:ℝ)+1 by linarith)
      (sub_nonneg.mpr ha'.le))
  rw [W_power ha' (by positivity : (0:ℝ) ≤ (n:ℝ)+1)] at hp
  unfold D
  linarith only [hp, lower_W ha ha' n, anti_W ha ha' (Nat.zero_le n)]

theorem sum_D (ha : 0 < α) (ha' : α < 1) (n : ℕ) :
    (∑ i ∈ range (n+1), D α i) ≤ W α 0 := by
  have H (m : ℕ) : (∑ i ∈ range (m+1), D α i) ≤ W α 0 - ((m:ℝ)+1)^(-α) := by
    induction m with
    | zero => simp [D]
    | succ m ih =>
      rw [sum_range_succ, D]
      have hu := upper_W ha ha' (Nat.succ_pos m)
      rw [Nat.cast_succ] at hu
      linarith only [hu,ih]
  exact (H n).trans (sub_le_self _ (rpow_nonneg (by positivity) _))

end NonLocalLib.Application.H7Continue
