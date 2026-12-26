module

public import NonLocalLib.Application.H7ContinueResponse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Discrete smoothing without contour inversion

The response with half the reaction, delayed by one time step,
dominates the time-weighted impulse response. This gives sharp
time powers even when the initial datum only belongs to L².
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7Continue
open Real Finset

variable {α p : ℝ} {n : ℕ}

theorem sum_W (ha' : α < 1) (n : ℕ) :
    (∑ i ∈ range n, W α i) = W α 0 * ((n:ℝ) * (n:ℝ)^(-α)) := by
  have h := sum_range_sub (fun i => (i:ℝ)^(1-α)) n
  simp only [Nat.cast_succ,Nat.cast_zero,zero_rpow (sub_pos.mpr ha').ne',sub_zero] at h
  rw [first_W ha',← W_power ha' (Nat.cast_nonneg _)]
  simp only [W,← Finset.sum_div,h]
  ring

theorem relax_smoothing (ha : 0 < α) (ha' : α < 1) (hp : 0 ≤ p) (hn : 0 < n) :
    p * relax α p n ≤ W α 0 * (n:ℝ)^(-α) := by
  cases n with
  | zero => exact (Nat.lt_irrefl _ hn).elim
  | succ n =>
    have hl (j : ℕ) (hj : j ∈ range (n+1)) :
        p * relax α p (n+1) ≤ - L1 α (relax α p) j := by
      have h := relax_row ha ha' hp j
      rw [row] at h
      exact (mul_le_mul_of_nonneg_left (relax_anti ha ha' hp (mem_range.mp hj)) hp).trans_eq
        (by linarith only [h])
    have hu (i : ℕ) (_ : i ∈ range (n+1)) :
        -(W α (n-i) * (relax α p (i+1)-relax α p 0)) ≤ W α (n-i) := by
      rw [relax_zero,mul_sub,mul_one]
      linarith only [mul_nonneg (pos_W ha ha' (n-i)).le (relax_nonnegative ha ha' hp (i+1))]
    have h := sum_le_sum hl
    rw [sum_neg_distrib,sum_L1,← sum_neg_distrib,sum_const,card_range,nsmul_eq_mul] at h
    have h' := h.trans (sum_le_sum hu)
    have hh := sum_range_reflect (W α) (n+1)
    rw [Nat.succ_sub_one,sum_W ha'] at hh
    rw [hh,mul_left_comm (W α 0)] at h'
    exact (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < ↑(n+1:ℕ))).mp h'

theorem relax_half (ha : 0 < α) (ha' : α < 1) (hp : 0 ≤ p) (j : ℕ) :
    relax α p j ≤ relax α (p/2) j := by
  apply row_compare ha ha' hp (by simp only [relax_zero,le_rfl]) _ (le_refl j)
  intro i _
  have hp' : 0 ≤ p/2 := by positivity
  have h := relax_row ha ha' hp' i
  rw [relax_row ha ha' hp,row]
  rw [row] at h
  linarith only [h,mul_nonneg hp (relax_nonnegative ha ha' hp' (i+1))]

theorem pulse_mass (ha : 0 < α) (ha' : α < 1) (hp : 0 ≤ p) (j : ℕ) :
    (∑ i ∈ range (j+1), W α (j-i) * pulse α p (i+1)) = p * relax α p (j+1) := by
  have h := relax_row ha ha' hp j
  rw [row,L1] at h
  have he (i : ℕ) : W α (j-i) * pulse α p (i+1) =
      -(W α (j-i) * (relax α p (i+1)-relax α p i)) := by rw [pulse_succ]; ring
  simp_rw [he]
  rw [sum_neg_distrib]
  linarith only [h]

theorem pulse_barrier (ha : 0 < α) (ha' : α < 1) (hp : 0 ≤ p) (j : ℕ) :
    (↑(j+1:ℕ):ℝ) * pulse α p (j+1) ≤ 4 * relax α (p/2) j := by
  have hp' : 0 ≤ p/2 := by positivity
  let y := fun i => 4 * delay (relax α (p/2)) i
  have hb (k : ℕ) : row α p (indexed (pulse α p)) k ≤ row α p y k := by
    dsimp only [y]
    rw [row_scale]
    cases k with
    | zero =>
      have he := pulse_row ha ha' hp 0
      simp [row,L1,pulse_zero] at he
      simp [row,L1,indexed,delay,relax_zero]
      linarith only [he,hp]
    | succ k =>
      have hu (i : ℕ) (hi : i ∈ range (k+1)) :
          (↑(k+1-i:ℕ):ℝ) * (W α (k+1-(i+1))-W α (k+1-i)) * pulse α p (i+1) ≤
            2 * (W α (k-i) * pulse α p (i+1)) := by
        have hi' := mem_range.mp hi
        rw [Nat.succ_sub_succ_eq_sub,show k+1-i=k-i+1 by omega,Nat.cast_succ,← mul_assoc 2]
        exact mul_le_mul_of_nonneg_right (commutator_W ha ha' _) (pulse_nonneg ha ha' hp _)
      have hx := sum_le_sum hu
      rw [← Finset.mul_sum,pulse_mass ha ha' hp] at hx
      have he := pulse_row ha ha' hp (k+1)
      simp only [Nat.succ_ne_zero,ite_false,row] at he
      have hh := relax_row ha ha' hp' k
      rw [row] at hh
      rw [row_delay,row,indexed_L1 (pulse_zero _ _),indexed,Nat.cast_succ (k+1),row]
      have hz := mul_le_mul_of_nonneg_left (relax_half ha ha' hp (k+1)) hp
      linarith only [hx,hh,hz,congrArg (fun x => (↑(k+1:ℕ)+1:ℝ) * x) he]
  have h := row_compare (v := indexed (pulse α p)) (w := y) ha ha' hp
    (by simp [indexed,y,delay,relax_zero]) (fun k _ => hb k) (le_refl (j+1))
  simpa only [indexed,y,delay,Nat.add_sub_cancel] using h

theorem pulse_bound (ha : 0 < α) (ha' : α < 1) (hp : 0 ≤ p) (j : ℕ) :
    (↑(j+1:ℕ):ℝ) * pulse α p (j+1) ≤ 4 :=
  (pulse_barrier ha ha' hp j).trans (by
    linarith only [relax_le_one ha ha' (by positivity : 0 ≤ p/2) j])

theorem pulse_smoothing (ha : 0 < α) (ha' : α < 1) (hp : 0 ≤ p) (hn : 0 < n) :
    (↑(n+1:ℕ):ℝ) * (p * pulse α p (n+1)) ≤ 8 * (W α 0 * (n:ℝ)^(-α)) := by
  linarith only [mul_le_mul_of_nonneg_left (pulse_barrier ha ha' hp n) hp,
    relax_smoothing ha ha' (by positivity : 0 ≤ p/2) hn]

#print axioms pulse_smoothing

end NonLocalLib.Application.H7Continue
