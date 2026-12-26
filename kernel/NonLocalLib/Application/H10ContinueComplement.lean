module

public import NonLocalLib.Application.H10ContinueSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H10 · Complementary kernels and the two factors of (3.2)

The row constructed from monotonicity is uniquely characterized on
the relevant triangle by (2.5). The running maximum includes the
zero row internally and is identified with the exact positive range
of the statement at every nonzero time.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H10Continue
open Finset Real NonLocalLib.Kernel.ComplementaryWeights
open scoped Classical

variable {α πA ρ Λ : ℝ} {A : ℕ → ℕ → ℝ} {s p g : ℕ → ℝ} {N n : ℕ}

/-- Complementary weights for row n, indexed from the oldest
increment. The value on inadmissible matrices is immaterial. -/
def inverse (A : ℕ → ℕ → ℝ) (n : ℕ) : ℕ → ℝ :=
  if h : ∃ p, Row A n p then Classical.choose h else fun _ => 0

theorem Grid.row (h : Grid α πA ρ s A N) (hn : n ≤ N) :
    Row A n (inverse A n) := by
  obtain ⟨P, hP⟩ := h.complements
  have h₀ : ∃ p, Row A n p := ⟨P n, hP n hn⟩
  rw [inverse, dite_eq_left h₀]
  exact Classical.choose_spec h₀

/-- Equation (2.5) determines every relevant entry of the inverse.
No sign condition or zero convention is needed on the competing row. -/
theorem Grid.identify (h : Grid α πA ρ s A N) (hn : n ≤ N)
    (hc : ∀ k < n, (∑ j ∈ range n, p j * (if k ≤ j then A (j+1) k else 0)) = 1) :
    ∀ i < n, p i = inverse A n i := by
  have aux (m : ℕ) : ∀ i < n, n-i ≤ m → p i = inverse A n i := by
    induction m with
    | zero => intro i hi hm; omega
    | succ m ih =>
      intro i hi hm
      have he := congrArg₂ (· - ·) (hc i hi) ((h.row hn).column i hi)
      rw [← sum_sub_distrib, sub_self, sum_eq_single i] at he
      · rw [ite_eq_left le_rfl, sub_eq_zero] at he
        exact mul_right_cancel₀ (h.pos i (hi.trans_le hn) i le_rfl).ne' he
      · intro j hj hji
        have hj' := mem_range.mp hj
        rcases lt_or_gt_of_ne hji with hlt | hgt
        · simp [not_le.mpr hlt]
        · rw [ih j hj' (by omega), sub_self]
      · exact fun hnot => (hnot (mem_range.mpr hi)).elim
  exact fun i hi => aux n i hi (by omega)

def forcing (A : ℕ → ℕ → ℝ) (g : ℕ → ℝ) (k : ℕ) :=
  ∑ j ∈ range k, inverse A k j * g (j+1)

def running (A : ℕ → ℕ → ℝ) (g : ℕ → ℝ) (k : ℕ) :=
  (range (k+1)).sup' ⟨0, mem_range.mpr (Nat.succ_pos k)⟩ (forcing A g)

/-- Maximum over exactly k = 1, …, n in (3.2). -/
def maxForcing (A : ℕ → ℕ → ℝ) (g : ℕ → ℝ) (hn : 0 < n) :=
  (range n).sup' ⟨0, mem_range.mpr hn⟩ (fun i => forcing A g (i+1))

theorem running_mono (A : ℕ → ℕ → ℝ) (g : ℕ → ℝ) : Monotone (running A g) :=
  fun _ _ hij => sup'_mono _ (range_mono (Nat.succ_le_succ hij)) _

theorem forcing_le (A : ℕ → ℕ → ℝ) (g : ℕ → ℝ) (n : ℕ) :
    forcing A g n ≤ running A g n :=
  le_sup' (forcing A g) (mem_range.mpr (Nat.lt_succ_self n))

theorem running_initial (A : ℕ → ℕ → ℝ) (g : ℕ → ℝ) : running A g 0 = 0 := by
  simp [running, forcing]

theorem Grid.running_eq (h : Grid α πA ρ s A N) (hn : 0 < n) (hn' : n ≤ N)
    (hg : ∀ i, 0 < i → i ≤ N → 0 ≤ g i) :
    running A g n = maxForcing A g hn := by
  apply le_antisymm
  · apply sup'_le
    rintro (_ | k) hk
    · have h₁ : 0 ≤ forcing A g 1 :=
        sum_nonneg (fun j hj => mul_nonneg ((h.row (hn.trans_le hn')).nonneg _)
          (hg _ (Nat.succ_pos _) ((mem_range.mp hj).trans_le (hn.trans_le hn'))))
      exact (by simpa [forcing] using h₁ : forcing A g 0 ≤ forcing A g 1).trans
        (le_sup' (fun i => forcing A g (i+1)) (mem_range.mpr hn))
    · exact le_sup' (fun i => forcing A g (i+1))
        (mem_range.mpr (Nat.lt_of_succ_lt_succ (mem_range.mp hk)))
  · apply sup'_le
    exact fun i hi => le_sup' (forcing A g) (mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hi)))

/-- Twice the Mittag–Leffler function with the exact argument in (3.2).
The index is held at the final time only outside the finite mesh. -/
def growth (α πA ρ Λ : ℝ) (s : ℕ → ℝ) (N i : ℕ) :=
  2 * mittagLeffler α (2 * max 1 ρ * πA * Λ * (s (min i N))^α)

theorem Grid.growth_mono (h : Grid α πA ρ s A N) (hΛ : 0 ≤ Λ) :
    Monotone (growth α πA ρ Λ s N) := by
  intro i j hij
  have hm : 0 ≤ 2 * max 1 ρ * πA * Λ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (zero_le_one.trans (le_max_left _ _))) h.factor.le) hΛ
  have hi := h.node_nonneg (min_le_right i N)
  exact mul_le_mul_of_nonneg_left
    (mittagLeffler_mono h.order (mul_nonneg hm (rpow_nonneg hi α))
      (mul_le_mul_of_nonneg_left (rpow_le_rpow hi
        (h.node_mono (min_le_min_right _ hij) (min_le_right _ _)) h.order.le) hm))
    (by norm_num)

theorem Grid.growth_initial (h : Grid α πA ρ s A N) (Λ : ℝ) :
    1 ≤ growth α πA ρ Λ s N 0 := by
  rw [growth, min_eq_left (Nat.zero_le N), h.initial, zero_rpow h.order.ne', mul_zero]
  linarith [mittagLeffler_ge_one h.order (le_refl (0:ℝ))]

/-- Absorb the entire earlier history in the fractional growth factor. -/
theorem Grid.envelope (h : Grid α πA ρ s A N) (hΛ : 0 ≤ Λ) (hn : n < N) :
    2 * (1 + Λ * ∑ j ∈ range n, inverse A (n+1) j * growth α πA ρ Λ s N (j+1)) ≤
      growth α πA ρ Λ s N (n+1) := by
  let μ := 2 * max 1 ρ * πA * Λ
  have he : (∑ j ∈ range n, inverse A (n+1) j * growth α πA ρ Λ s N (j+1)) =
      2 * ∑ j ∈ range n, inverse A (n+1) j * mittagLeffler α (μ * (s (j+1)) ^ α) := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    rw [growth, min_eq_left (show j+1 ≤ N by omega)]
    unfold μ
    ring
  rw [he, growth, min_eq_left hn]
  have hx := h.convolve hn (h.row hn) hΛ
  dsimp only [μ] at *
  linarith only [hx]

#print axioms Grid.envelope

end NonLocalLib.Application.H10Continue
