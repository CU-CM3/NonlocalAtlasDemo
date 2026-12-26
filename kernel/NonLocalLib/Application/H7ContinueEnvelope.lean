module

public import NonLocalLib.Application.H7ContinueWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Summing a centered discrete load

The time weight cancels the apparent harmonic series. A pointwise
bound and a bound on the time-weighted increment suffice.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7Continue
open Real Finset

variable {E : Type*} [NormedAddCommGroup E] {d : ℕ → ℝ} {f : ℕ → E} {n i : ℕ}

structure Envelope (n : ℕ) (d : ℕ → ℝ) (f : ℕ → E) : Prop where
  anti : Antitone d
  bound : ∀ i < n, ‖f i‖ ≤ d i
  change : ∀ i, i+1 < n → (↑(i+1:ℕ):ℝ) * ‖f i - f (i+1)‖ ≤ 8 * d i

theorem Envelope.distance (h : Envelope n d f) (hi : i < n) :
    (n:ℝ) * ‖f i - f (n-1)‖ ≤ 10 * (↑(n-i:ℕ):ℝ) * d i := by
  have hd := (norm_nonneg _).trans (h.bound i hi)
  have h₁ (j : ℕ) (hj : i ≤ j) (hj' : j < n) :
      (i:ℝ) * ‖f i-f j‖ ≤ 8 * ((j:ℝ)-i) * d i := by
    induction j, hj using Nat.le_induction with
    | base => simp
    | succ j hij ih =>
      have ht : ‖f i-f (j+1)‖ ≤ ‖f i-f j‖ + ‖f j-f (j+1)‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (f i-f j) (f j-f (j+1))
      have hx := (mul_le_mul_of_nonneg_right
        (show (i:ℝ) ≤ (↑(j+1:ℕ):ℝ) by exact_mod_cast hij.trans (Nat.le_succ j))
        (norm_nonneg (f j-f (j+1)))).trans ((h.change j hj').trans
          (mul_le_mul_of_nonneg_left (h.anti hij) (by norm_num : (0:ℝ) ≤ 8)))
      rw [Nat.cast_succ]
      linarith only [ih (by omega),hx,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg i)]
  have hin : i ≤ n-1 := by omega
  have hnn : n-1 < n := by omega
  have hx := h₁ (n-1) hin hnn
  have hy := (norm_sub_le (f i) (f (n-1))).trans
    (add_le_add (h.bound i hi) ((h.bound _ hnn).trans (h.anti hin)))
  have hz := mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr
    (show (i:ℝ) ≤ n by exact_mod_cast hi.le))
  rw [Nat.cast_sub hi.le]
  rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at hx
  linarith only [hx,hy,hz,hd]

theorem Envelope.sum_bound (h : Envelope n d f) (hn : 0 < n) :
    (n:ℝ) * ‖f (n-1)‖ ≤ ∑ i ∈ range n, d i := by
  have hh := sum_le_sum (s := range n) fun i hi =>
    (h.bound (n-1) (by omega)).trans (h.anti (show i ≤ n-1 by
      have := mem_range.mp hi
      omega))
  rwa [sum_const,card_range,nsmul_eq_mul] at hh

theorem Envelope.centered (h : Envelope n d f) :
    (n:ℝ) * ∑ i ∈ range n, (4 / (↑(n-i:ℕ):ℝ)) * ‖f i-f (n-1)‖ ≤
      40 * ∑ i ∈ range n, d i := by
  rw [Finset.mul_sum,Finset.mul_sum]
  apply sum_le_sum
  intro i hi
  have hpos : (0:ℝ) < ↑(n-i:ℕ) := by exact_mod_cast Nat.sub_pos_of_lt (mem_range.mp hi)
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (h.distance (mem_range.mp hi)) (by positivity :
    0 ≤ (4:ℝ) / (↑(n-i:ℕ):ℝ))).trans_eq ?_
  rw [← mul_assoc,mul_comm 10,← mul_assoc,div_mul_cancel₀ _ hpos.ne']
  ring

end NonLocalLib.Application.H7Continue
