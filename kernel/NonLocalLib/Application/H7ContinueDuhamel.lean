module

public import NonLocalLib.Application.H7ContinueResponse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# H7 · Scalar discrete variation of constants

The inhomogeneous equation is solved by superposition of delayed
pulses, with the present value of the forcing separated before
taking norms. This separation avoids a logarithmic loss.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7Continue
open Real Finset

variable {α p : ℝ} {N n : ℕ} {v f w : ℕ → ℝ}

def dconv (α p : ℝ) (f : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ range n, pulse α p (n-i) * f i

theorem row_add (α p : ℝ) (v w : ℕ → ℝ) (n : ℕ) :
    row α p (fun i => v i+w i) n = row α p v n + row α p w n := by
  have he : (fun i => v i+w i) = fun i => v i - (-1) * w i := by
    funext i
    ring
  rw [he,row_sub α p v (fun i => -1*w i),row_scale]
  ring

theorem dconv_split (α p : ℝ) (f : ℕ → ℝ) :
    dconv α p f = fun j => f 0 * pulse α p j + delay (dconv α p (fun i => f (i+1))) j := by
  funext j
  cases j with
  | zero => simp [dconv,pulse_zero,delay]
  | succ j =>
    rw [dconv,sum_range_succ',Nat.sub_zero,mul_comm (pulse α p (j+1)),add_comm]
    simp only [delay,dconv,Nat.sub_zero,Nat.succ_sub_succ_eq_sub]

theorem dconv_row (ha : 0 < α) (ha' : α < 1) (hp : 0 ≤ p) (f : ℕ → ℝ) (j : ℕ) :
    row α p (dconv α p f) j = p * f j := by
  induction j generalizing f with
  | zero =>
    rw [dconv_split,row_add,row_scale,pulse_row ha ha' hp]
    simp [row,L1,delay,dconv,mul_comm]
  | succ j ih =>
    rw [dconv_split,row_add,row_scale,pulse_row ha ha' hp,row_delay,ih]
    simp

theorem row_unique (ha : 0 < α) (ha' : α < 1) (hp : 0 ≤ p)
    (h₀ : v 0 = w 0) (he : ∀ j < N, row α p v j = row α p w j) (hn : n ≤ N) :
    v n = w n :=
  (row_compare ha ha' hp h₀.le (fun j hj => (he j hj).le) hn).antisymm
    (row_compare ha ha' hp h₀.ge (fun j hj => (he j hj).ge) hn)

theorem row_relax (ha : 0 < α) (ha' : α < 1) (hp : 0 ≤ p)
    (he : ∀ j < N, row α p v j = 0) (hn : n ≤ N) :
    v n = relax α p n * v 0 := by
  rw [mul_comm]
  apply row_unique (w := fun i => v 0 * relax α p i) ha ha' hp _ _ hn
  · rw [relax_zero,mul_one]
  · intro j hj
    rw [he j hj,row_scale,relax_row ha ha' hp,mul_zero]

theorem row_solution (ha : 0 < α) (ha' : α < 1) (hp : 0 ≤ p)
    (he : ∀ j < N, row α p v j = p * f j) (hn : n ≤ N) :
    v n = relax α p n * v 0 + dconv α p f n := by
  rw [mul_comm]
  apply row_unique (w := fun i => v 0 * relax α p i + dconv α p f i) ha ha' hp _ _ hn
  · simp [relax_zero,dconv]
  · intro j hj
    rw [he j hj,row_add,row_scale,relax_row ha ha' hp,dconv_row ha ha' hp,mul_zero,zero_add]

theorem sum_pulse (α p : ℝ) (n : ℕ) :
    (∑ i ∈ range n, pulse α p (n-i)) = 1 - relax α p n := by
  cases n with
  | zero => simp [relax_zero]
  | succ n =>
    rw [← sum_range_reflect (fun i => pulse α p (n+1-i)),Nat.succ_sub_one]
    have he : (∑ i ∈ range (n+1), pulse α p (n+1-(n-i))) =
        ∑ i ∈ range (n+1), (relax α p i-relax α p (i+1)) := by
      apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      rw [show n+1-(n-i) = i+1 by omega,pulse_succ]
    rw [he,sum_range_sub',relax_zero]

theorem row_centered (ha : 0 < α) (ha' : α < 1) (hp : 0 ≤ p)
    (he : ∀ j < N, row α p v j = p * f j) (hn : n ≤ N) (a : ℝ) :
    v n = relax α p n * v 0 + (1-relax α p n) * a +
      ∑ i ∈ range n, pulse α p (n-i) * (f i-a) := by
  rw [row_solution ha ha' hp he hn,dconv,← sum_pulse,sum_mul]
  simp only [mul_sub,sum_sub_distrib]
  ring

#print axioms row_centered

end NonLocalLib.Application.H7Continue
