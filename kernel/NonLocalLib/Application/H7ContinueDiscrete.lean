module

public import NonLocalLib.Application.H7ContinueConvolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Two estimates for the same discrete scalar error

Multiplying the error by its time index gives a commutator. The
accumulated equation controls that term, and the maximum principle
then gives simultaneous control using and ignoring the reaction.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7Continue
open Real Finset NonLocalLib.Kernel

variable {α q B : ℝ} {N n : ℕ} {v w r : ℕ → ℝ}

def indexed (v : ℕ → ℝ) (k : ℕ) := (k:ℝ)*v k

theorem L1_sub (α : ℝ) (v w : ℕ → ℝ) (n : ℕ) :
    L1 α (fun k => v k-w k) n = L1 α v n - L1 α w n := by
  unfold L1
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem L1_neg (α : ℝ) (v : ℕ → ℝ) (n : ℕ) :
    L1 α (fun k => -v k) n = - L1 α v n := by
  unfold L1
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem L1_rearrange (α : ℝ) (v : ℕ → ℝ) (n : ℕ) :
    L1 α v n = W α n * (v (n+1)-v 0) + ∑ i ∈ range n,
      (W α (n-(i+1))-W α (n-i)) * (v (n+1)-v (i+1)) := by
  exact MemoryStep.rearrange (fun i => W α (n-i)) v n

theorem L1_at_max (ha : 0 < α) (ha' : α < 1) (hv : ∀ k ≤ n+1, v k ≤ v (n+1)) :
    W α n * (v (n+1)-v 0) ≤ L1 α v n := by
  exact MemoryStep.at_new_max (A := fun i => W α (n-i)) (Nat.succ_pos n)
    (fun _ _ => anti_W ha ha' (Nat.sub_le_sub_left (Nat.le_succ _) n)) hv

/-- At the running maximum the oldest positive weight controls the
rise since the initial time. The reaction gives a second bound. -/
theorem maximum (ha : 0 < α) (ha' : α < 1) (hq : 0 ≤ q)
    (hB : 0 ≤ B) (h₀ : v 0 = 0)
    (he : ∀ j < N, L1 α v j + q*v (j+1) ≤ B) (hn : n ≤ N) :
    q * v n ≤ B ∧ v n ≤ B * (n:ℝ)^α := by
  by_cases hv : v n ≤ 0
  · exact ⟨(mul_nonpos_of_nonneg_of_nonpos hq hv).trans hB,
      hv.trans (mul_nonneg hB (rpow_nonneg (Nat.cast_nonneg _) _))⟩
  obtain ⟨m,hm,hmax⟩ := (range (n+1)).exists_max_image v ⟨n,mem_range.mpr (Nat.lt_succ_self _)⟩
  have hm' := Nat.le_of_lt_succ (mem_range.mp hm)
  have hmn := hmax n (mem_range.mpr (Nat.lt_succ_self _))
  have hv' := (lt_of_not_ge hv).trans_le hmn
  cases m with
  | zero => exact (hv'.ne h₀.symm).elim
  | succ m =>
    have hh := L1_at_max (v := v) (n := m) ha ha'
      (fun k hk => hmax k (mem_range.mpr (Nat.lt_succ_of_le (hk.trans hm'))))
    rw [h₀,sub_zero] at hh
    have hle := (add_le_add_left hh (q*v (m+1))).trans (he m (hm'.trans hn))
    refine ⟨(mul_le_mul_of_nonneg_left hmn hq).trans
      ((le_add_of_nonneg_left (mul_nonneg (pos_W ha ha' m).le hv'.le)).trans hle),?_⟩
    have hw := (mul_le_mul_of_nonneg_right (lower_W ha ha' m) hv'.le).trans
      ((le_add_of_nonneg_right (mul_nonneg hq hv'.le)).trans hle)
    rw [rpow_neg (by positivity), inv_mul_le_iff₀ (by positivity), mul_comm _ B] at hw
    exact (hmn.trans hw).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (by positivity) (by exact_mod_cast hm') ha.le) hB)

theorem discrete_nonneg (ha : 0 < α) (ha' : α < 1) (hq : 0 ≤ q)
    (h₀ : v 0 = 0) (he : ∀ j < N, 0 ≤ L1 α v j + q*v (j+1)) (hn : n ≤ N) :
    0 ≤ v n := by
  have hle (j : ℕ) (hj : j < N) : L1 α (fun i => -v i) j + q * (-v (j+1)) ≤ 0 := by
    rw [L1_neg]
    linarith only [he j hj]
  have h := (maximum (v := fun i => -v i) ha ha' hq le_rfl
    (by rw [h₀,neg_zero]) hle hn).2
  rwa [zero_mul,neg_nonpos] at h

/-- An exact commutator sum before estimation. -/
theorem indexed_L1 (h₀ : v 0 = 0) (α : ℝ) (n : ℕ) :
    L1 α (indexed v) n = ((n:ℝ)+1) * L1 α v n +
      ∑ i ∈ range n, (↑(n-i:ℕ):ℝ) * (W α (n-(i+1))-W α (n-i)) * v (i+1) := by
  rw [L1_rearrange, L1_rearrange, mul_add, add_assoc, Finset.mul_sum,
    ← sum_add_distrib]
  congr 1
  · simp only [indexed,h₀, Nat.cast_succ]
    ring
  · refine sum_congr rfl fun i hi => ?_
    unfold indexed
    rw [Nat.cast_sub (mem_range.mp hi).le]
    push_cast
    ring

theorem integrated_history (hq : 0 ≤ q) (h₀ : v 0 = 0)
    (hv : ∀ k ≤ n, 0 ≤ v k) (he : ∀ j < n, L1 α v j + q*v (j+1) = r j) :
    (∑ i ∈ range n, W α (n-(i+1)) * v (i+1)) ≤ ∑ j ∈ range n, r j := by
  cases n with
  | zero => simp
  | succ n =>
    have hh := sum_le_sum (s := range (n+1)) (fun i hi =>
      (le_add_of_nonneg_right (mul_nonneg hq (hv (i+1) (mem_range.mp hi)))).trans_eq
        (he i (mem_range.mp hi)))
    rw [sum_L1] at hh
    simpa only [Nat.succ_sub_succ_eq_sub,h₀,sub_zero] using hh

theorem indexed_bound (ha : 0 < α) (ha' : α < 1) (hq : 0 ≤ q) (h₀ : v 0 = 0)
    (hv : ∀ k ≤ n, 0 ≤ v k) (he : ∀ j ≤ n, L1 α v j + q*v (j+1) = r j) :
    L1 α (indexed v) n + q * indexed v (n+1) ≤
      ((n:ℝ)+1) * r n + 2 * ∑ j ∈ range n, r j := by
  have hbound (i : ℕ) (hi : i ∈ range n) :
      (↑(n-i:ℕ):ℝ) * (W α (n-(i+1))-W α (n-i)) * v (i+1) ≤
        2 * (W α (n-(i+1)) * v (i+1)) := by
    have hi' := mem_range.mp hi
    rw [show n-i = n-(i+1)+1 by omega,Nat.cast_succ, ← mul_assoc 2]
    exact mul_le_mul_of_nonneg_right (commutator_W ha ha' _) (hv _ hi')
  have hb := sum_le_sum hbound
  rw [← Finset.mul_sum] at hb
  have hh := hb.trans (mul_le_mul_of_nonneg_left
    (integrated_history hq h₀ hv (fun j hj => he j hj.le)) (by norm_num))
  rw [indexed_L1 h₀,indexed,Nat.cast_succ,← he n le_rfl]
  linarith only [hh]

end NonLocalLib.Application.H7Continue
