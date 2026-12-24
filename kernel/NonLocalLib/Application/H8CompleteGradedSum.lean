module

public import NonLocalLib.Application.H8CompleteGradedCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H8 · Telescoping the interpolation errors

Proof of the estimate in Lemma 5.2 for the pure power envelope.
The first interval and the terminal interval are evaluated separately.
On the remaining intervals two monotone sequences suffice, namely
the Caputo kernel and its truncation at (t_n/2)^(−α).
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H8Complete.Graded
open NonLocalLib.Application.H8 Real Set NonLocalLib.Kernel.CaputoCell
open NonLocalLib.Kernel.CaputoInterpolation NonLocalLib.Kernel.CaputoInitial
open NonLocalLib.Kernel.L1Formula NonLocalLib.Kernel.MemoryStep

variable {n k N : ℕ} {r α T M : ℝ} {u v w : ℝ → ℝ}

def contribution (α : ℝ) (z : ℕ → ℝ) (n : ℕ) (u v : ℝ → ℝ) (k : ℕ) :=
  cell α (z n) (z k) (z (k+1)) u v

def multiplier (α : ℝ) (z : ℕ → ℝ) (n : ℕ) (k : ℕ) :=
  kernel α (z n) (z k)

def truncated (α : ℝ) (z : ℕ → ℝ) (n : ℕ) (k : ℕ) :=
  min (multiplier α z n k) (cap α (z n))

def initialFactor (α M : ℝ) := (M + M/α) * factor α

def middleFactor (α r M : ℝ) := coefficient M r * 2^α + 16 * coefficient M r

def terminalFactor (α r M : ℝ) := 16 * coefficient M r / (1-α)

theorem initial_estimate (ha : 0 < α) (ha' : α < 1) (hT : 0 < T)
    (hr : 1 ≤ r) (hN : 0 < N) (hn : 0 < n) (hnN : n ≤ N)
    (H : Layer α T M u v w) :
    |contribution α (grid T r N) n u v 0| ≤ initialFactor α M * (n:ℝ)^(-order α r) := by
  have hz := grid_strict hT hr hN
  have ht := (hz.monotone hnN).trans (grid_end hN).le
  have h := H.first ha ha' (positive hT hr hN (Nat.succ_pos 0)) (hz.monotone hn) ht
  unfold contribution initialFactor
  rw [grid_zero T (zero_lt_one.trans_le hr)]
  have hm := H.nonneg
  refine h.trans ?_
  rw [mul_assoc _ ((grid T r N 1)^α)]
  exact mul_le_mul_of_nonneg_left (first_scale ha hT hr hN hn)
    (mul_nonneg (by positivity) (factor_nonneg ha ha'))

theorem terminal_estimate (ha : 0 < α) (ha' : α < 1) (hT : 0 < T)
    (hr : 1 ≤ r) (hN : 0 < N) (hk : 0 < k) (hkN : k+1 ≤ N)
    (H : Layer α T M u v w) :
    |contribution α (grid T r N) (k+1) u v k| ≤
      terminalFactor α r M * ((k+1:ℕ):ℝ)^(-order α r) := by
  have hz := grid_strict hT hr hN
  have ht := (hz.monotone hkN).trans (grid_end hN).le
  have h := H.last ha' (positive hT hr hN hk) (hz (Nat.lt_succ_self k)) ht
  have e := fine_cost ha hT hr hN H.nonneg hk (Nat.le_succ k) (by omega)
  refine h.trans ?_
  rw [terminalFactor, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right e
    (rpow_nonneg (sub_nonneg.mpr (hz (Nat.lt_succ_self k)).le) _)).trans
      (fine_rate ha hT hr hN H.nonneg k)) (sub_nonneg.mpr ha'.le)

/-- On early cells one uses the capped kernel, on late cells the
sharper error mass. Adding the two nonnegative upper bounds gives
a single summand valid across the transition. -/
theorem middle_cell (ha : 0 < α) (ha' : α < 1) (hT : 0 < T)
    (hr : 1 ≤ r) (hN : 0 < N) (hk : 0 < k) (hkn : k+1 < n) (hnN : n ≤ N)
    (H : Layer α T M u v w) :
    |contribution α (grid T r N) n u v k| ≤
      coarse M r α (grid T r N n) n *
        (truncated α (grid T r N) n (k+1) - truncated α (grid T r N) n k) +
      fine M r α (grid T r N n) n *
        (multiplier α (grid T r N) n (k+1) - multiplier α (grid T r N) n k) := by
  have hz := grid_strict hT hr hN
  have ht := (hz.monotone hnN).trans (grid_end hN).le
  have hp := positive hT hr hN (show 0 < n by omega)
  have hb := H.older ha ha' (positive hT hr hN hk) (hz (Nat.lt_succ_self k)) (hz hkn) ht
  have hm : multiplier α (grid T r N) n k ≤ multiplier α (grid T r N) n (k+1) :=
    (kernel_bounds ha (hz hkn) (right_mem_Icc.mpr (hz (Nat.lt_succ_self k)).le)).1
  have hm' : truncated α (grid T r N) n k ≤ truncated α (grid T r N) n (k+1) :=
    min_le_min hm le_rfl
  rcases le_or_gt (2*(k+1)) n with h|h
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (fine_nonneg H.nonneg hp)
      (sub_nonneg.mpr hm))
    unfold truncated multiplier
    rw [cap_eq ha hT hr hN (by omega) h, cap_eq ha hT hr hN (by omega) (by omega)]
    exact hb.trans (mul_le_mul_of_nonneg_right
      (coarse_cost ha hT hr hN H.nonneg hk (by omega)) (sub_nonneg.mpr hm))
  · refine le_add_of_nonneg_of_le (mul_nonneg (coarse_nonneg H.nonneg hp)
      (sub_nonneg.mpr hm')) ?_
    exact hb.trans (mul_le_mul_of_nonneg_right
      (fine_cost ha hT hr hN H.nonneg hk (by omega) h) (sub_nonneg.mpr hm))

theorem telescoping {m : ℕ} {f g e : ℕ → ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hf : 0 ≤ f 1) (hg : 0 ≤ g 1)
    (h : ∀ j < m, |e (j+1)| ≤ A * (f (j+1+1) - f (j+1)) +
      B * (g (j+1+1) - g (j+1))) :
    |∑ j ∈ Finset.range m, e (j+1)| ≤ A * f (m+1) + B * g (m+1) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun j hj => h j (Finset.mem_range.mp hj))).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_range_sub (fun j => f (j+1)), Finset.sum_range_sub (fun j => g (j+1))]
  exact add_le_add (mul_le_mul_of_nonneg_left (sub_le_self _ hf) hA)
    (mul_le_mul_of_nonneg_left (sub_le_self _ hg) hB)

theorem middle_estimate (ha : 0 < α) (ha' : α < 1) (hT : 0 < T)
    (hr : 1 ≤ r) (hN : 0 < N) (hkN : k+2 ≤ N)
    (H : Layer α T M u v w) :
    |∑ j ∈ Finset.range k, contribution α (grid T r N) (k+2) u v (j+1)| ≤
      middleFactor α r M * ((k+2:ℕ):ℝ)^(-order α r) := by
  have hp := positive hT hr hN (Nat.succ_pos (k+1))
  have hm : 0 ≤ multiplier α (grid T r N) (k+2) 1 :=
    rpow_nonneg (sub_nonneg.mpr ((grid_strict hT hr hN).monotone (by omega))) _
  have hf : 0 ≤ truncated α (grid T r N) (k+2) 1 := le_min hm (cap_nonneg hp)
  refine (telescoping (coarse_nonneg H.nonneg hp) (fine_nonneg H.nonneg hp) hf hm
    (fun j hj => middle_cell ha ha' hT hr hN (Nat.succ_pos j) (by omega) hkN H)).trans ?_
  unfold middleFactor
  rw [add_mul]
  refine add_le_add ?_ (fine_rate ha hT hr hN H.nonneg (k+1))
  exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (coarse_nonneg H.nonneg hp)).trans_eq
    (coarse_rate hp)

#print axioms initial_estimate
#print axioms terminal_estimate
#print axioms middle_estimate

end NonLocalLib.Application.H8Complete.Graded
