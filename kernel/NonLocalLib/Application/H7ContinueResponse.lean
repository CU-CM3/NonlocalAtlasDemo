module

public import NonLocalLib.Application.H7ContinueDiscrete
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · The scalar L1 response

The decrement of the solution with unit initial data is the
response to a unit pulse. We work with the dimensionless reaction
p = Gamma(1−α) τ^α λ throughout.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7Continue
open Real Finset

variable {α p r : ℝ} {N n : ℕ} {v w : ℕ → ℝ}

def row (α p : ℝ) (v : ℕ → ℝ) (j : ℕ) := L1 α v j + p * v (j+1)

theorem row_history (α p : ℝ) (v : ℕ → ℝ) (n : ℕ) :
    row α p v n = (W α 0 + p) * v (n+1) -
      (W α n * v 0 + ∑ i ∈ range n, (W α (n-(i+1))-W α (n-i)) * v (i+1)) := by
  have ht := sum_range_sub (fun i => W α (n-i)) n
  simp only [Nat.sub_self,Nat.sub_zero] at ht
  rw [row,L1_rearrange]
  simp only [mul_sub]
  rw [sum_sub_distrib,← sum_mul,ht]
  ring

theorem row_sub (α p : ℝ) (v w : ℕ → ℝ) (n : ℕ) :
    row α p (fun i => v i-w i) n = row α p v n - row α p w n := by
  simp only [row,L1_sub]
  ring

theorem row_scale (α p a : ℝ) (v : ℕ → ℝ) (n : ℕ) :
    row α p (fun i => a * v i) n = a * row α p v n := by
  rw [row,row,mul_add]
  congr 1
  · rw [L1,L1,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · ring

theorem row_nonneg (ha : 0 < α) (ha' : α < 1) (hp : 0 ≤ p)
    (h₀ : 0 ≤ v 0) (he : ∀ j < N, 0 ≤ row α p v j) (hn : n ≤ N) : 0 ≤ v n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact h₀
    | succ n =>
      have h := he n hn
      rw [row_history,sub_nonneg] at h
      apply nonneg_of_mul_nonneg_right _ (add_pos_of_pos_of_nonneg (pos_W ha ha' 0) hp)
      refine le_trans (add_nonneg (mul_nonneg (pos_W ha ha' n).le h₀) (sum_nonneg ?_)) h
      intro i hi
      exact mul_nonneg (sub_nonneg.mpr (anti_W ha ha' (Nat.sub_le_sub_left (Nat.le_succ i) n)))
        (ih (i+1) (Nat.succ_lt_succ (mem_range.mp hi)) ((mem_range.mp hi).trans hn))

theorem row_compare (ha : 0 < α) (ha' : α < 1) (hp : 0 ≤ p)
    (h₀ : v 0 ≤ w 0) (he : ∀ j < N, row α p v j ≤ row α p w j) (hn : n ≤ N) :
    v n ≤ w n := by
  exact sub_nonneg.mp (row_nonneg (v := fun i => w i-v i) ha ha' hp
    (sub_nonneg.mpr h₀) (fun j hj => by rw [row_sub]; exact sub_nonneg.mpr (he j hj)) hn)

def relax (α p : ℝ) (n : ℕ) : ℝ :=
  Nat.strongRecOn (motive := fun _ => ℝ) n fun k =>
    match k with
    | 0 => fun _ => 1
    | j+1 => fun f =>
      (W α j + ∑ i ∈ (range j).attach,
        (W α (j-(i.val+1))-W α (j-i.val)) *
          f (i.val+1) (Nat.succ_lt_succ (mem_range.mp i.property))) / (W α 0 + p)

theorem relax_zero (α p : ℝ) : relax α p 0 = 1 := by
  rw [relax,Nat.strongRecOn_eq]

theorem relax_row (ha : 0 < α) (ha' : α < 1) (hp : 0 ≤ p) (j : ℕ) :
    row α p (relax α p) j = 0 := by
  rw [row_history,relax_zero,mul_one]
  have hd := (add_pos_of_pos_of_nonneg (pos_W ha ha' 0) hp).ne'
  have he : relax α p (j+1) = (W α j +
      ∑ i ∈ range j, (W α (j-(i+1))-W α (j-i)) * relax α p (i+1)) / (W α 0+p) := by
    rw [← sum_attach,relax,Nat.strongRecOn_eq]
    rfl
  rw [he,mul_div_cancel₀ _ hd,sub_self]

theorem relax_nonnegative (ha : 0 < α) (ha' : α < 1) (hp : 0 ≤ p) (j : ℕ) :
    0 ≤ relax α p j :=
  row_nonneg ha ha' hp (by rw [relax_zero]; exact zero_le_one)
    (fun k _ => (relax_row ha ha' hp k).ge) (le_refl j)

def delay (v : ℕ → ℝ) (j : ℕ) := v (j-1)

def pulse (α p : ℝ) (j : ℕ) := delay (relax α p) j - relax α p j

theorem pulse_zero (α p : ℝ) : pulse α p 0 = 0 := by simp [pulse,delay]

theorem pulse_succ (α p : ℝ) (j : ℕ) :
    pulse α p (j+1) = relax α p j - relax α p (j+1) := by simp [pulse,delay]

theorem row_delay (α p : ℝ) (v : ℕ → ℝ) (j : ℕ) :
    row α p (delay v) (j+1) = row α p v j := by
  rw [row,L1,sum_range_succ']
  simp only [delay,Nat.zero_sub,sub_self,mul_zero,add_zero,
    Nat.succ_sub_succ_eq_sub]
  rfl

theorem pulse_row (ha : 0 < α) (ha' : α < 1) (hp : 0 ≤ p) (j : ℕ) :
    row α p (pulse α p) j = if j = 0 then p else 0 := by
  unfold pulse
  rw [row_sub,relax_row ha ha' hp,sub_zero]
  cases j with
  | zero => simp [row,L1,delay,relax_zero]
  | succ j => simp [row_delay,relax_row ha ha' hp]

theorem pulse_nonneg (ha : 0 < α) (ha' : α < 1) (hp : 0 ≤ p) (j : ℕ) :
    0 ≤ pulse α p j := by
  apply row_nonneg ha ha' hp (by rw [pulse_zero]) _ (le_refl j)
  intro i _
  rw [pulse_row ha ha' hp]
  split <;> simp [hp]

theorem relax_anti (ha : 0 < α) (ha' : α < 1) (hp : 0 ≤ p) :
    Antitone (relax α p) :=
  antitone_nat_of_succ_le (fun j => sub_nonneg.mp (by
    rw [← pulse_succ]; exact pulse_nonneg ha ha' hp _))

theorem relax_le_one (ha : 0 < α) (ha' : α < 1) (hp : 0 ≤ p) (j : ℕ) :
    relax α p j ≤ 1 :=
  (relax_anti ha ha' hp (Nat.zero_le j)).trans_eq (relax_zero α p)

#print axioms relax_anti

end NonLocalLib.Application.H7Continue
