module

public import NonLocalLib.Application.H10ContinueComplement

/-!
# H10 · Fractional Grönwall inequality for squared values

Theorem 3.1 of Liao, McLean and Zhang, arXiv:1803.09879v3, pp. 9–11.
Each sign assumption is limited to the listed finite range. During
the induction the sequences can be extended by any nonnegative values
outside those ranges. The extension is eliminated from the result.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H10Continue
open Finset Real NonLocalLib.Kernel.MemoryStep NonLocalLib.Application.H10

variable {α πA ρ Λ θ : ℝ} {A : ℕ → ℕ → ℝ} {s v g lam : ℕ → ℝ} {N n : ℕ}

/-- Every lag prefix is controlled by the full sum in the hypothesis. -/
theorem lag_bound (hl : ∀ i < N, 0 ≤ lam i) (hs : (∑ i ∈ range N, lam i) ≤ Λ)
    (j : ℕ) (hj : j < N) : (∑ k ∈ range (j+1), lam (j-k)) ≤ Λ := by
  have he := sum_range_reflect lam (j+1)
  rw [Nat.succ_sub_one] at he
  rw [he]
  exact (sum_le_sum_of_subset_of_nonneg (range_mono hj)
    (fun i hi _ => hl i (mem_range.mp hi))).trans hs

theorem forcing_extension (A : ℕ → ℕ → ℝ) (hg : ∀ i, 0 < i → i ≤ N → 0 ≤ g i)
    (hn : n ≤ N) : forcing A (fun i => max 0 (g i)) n = forcing A g n := by
  exact sum_congr rfl fun i hi => congrArg (inverse A n i * ·)
    (max_eq_right (hg _ (Nat.succ_pos _) ((mem_range.mp hi).trans_le hn)))

-- claim: H10-t3-1@1
/-- Theorem 3.1, (3.2), on a nonuniform grid under A1–A3 and (3.1).
The product form of the step bound includes Λ = 0. The complementary
weights are constructed and identified by (2.5). The series estimate
is derived from the grid assumptions in `Grid.convolve`. -/
theorem Grid.quadratic (h : Grid α πA ρ s A N) (hθ : 0 ≤ θ) (hθ' : θ < 1)
    (hv : ∀ k ≤ N, 0 ≤ v k) (hg : ∀ i, 0 < i → i ≤ N → 0 ≤ g i)
    (hl : ∀ i < N, 0 ≤ lam i) (hs : (∑ i ∈ range N, lam i) ≤ Λ)
    (hτ : ∀ j < N, (s (j+1)-s j)^α * 2 * πA * Gamma (2-α) * Λ ≤ 1)
    (step : ∀ j < N, difference (A (j+1)) (fun k => (v k)^2) (j+1) ≤
      (∑ k ∈ range (j+1), lam (j-k) * (blend θ v k)^2) + blend θ v j * g (j+1)) :
    ∀ n, ∀ hn : 0 < n, n ≤ N →
      v n ≤ 2 * mittagLeffler α (2 * max 1 ρ * πA * Λ * (s n)^α) *
        (v 0 + maxForcing A g hn) := by
  let u := fun i => max 0 (v i)
  let f := fun i => max 0 (g i)
  let l := fun i => max 0 (lam i)
  have hu (i : ℕ) (hi : i ≤ N) : u i = v i := max_eq_right (hv i hi)
  have hf (j : ℕ) (hj : j < N) : f (j+1) = g (j+1) :=
    max_eq_right (hg _ (Nat.succ_pos j) hj)
  have he (i : ℕ) (hi : i < N) : l i = lam i := max_eq_right (hl i hi)
  have hl' : (∑ i ∈ range N, l i) ≤ Λ :=
    (sum_congr rfl fun i hi => he i (mem_range.mp hi)).trans_le hs
  have hΛ : 0 ≤ Λ := (sum_nonneg (fun i hi => hl i (mem_range.mp hi))).trans hs
  have hb (j : ℕ) (hj : j < N) : blend θ u j = blend θ v j := by
    rw [blend, blend, hu _ hj, hu _ hj.le]
  have step' (j : ℕ) (hj : j < N) :
      difference (A (j+1)) (fun k => (u k)^2) (j+1) ≤
        (∑ k ∈ range (j+1), l (j-k) * (blend θ u k)^2) + blend θ u j * f (j+1) := by
    rw [hb _ hj, hf _ hj]
    refine Eq.trans_le ?_ ((step j hj).trans_eq ?_)
    · refine sum_congr rfl fun k hk => ?_
      have hk' := mem_range.mp hk
      simp only [hu (k+1) (by omega), hu k (by omega)]
    · refine congrArg (· + _) (sum_congr rfl fun k hk => ?_)
      have hk' := mem_range.mp hk
      rw [he _ (by omega), hb _ (by omega)]
  have hforce (k : ℕ) (hk : k ≤ N) : u 0 + forcing A f k ≤ v 0 + running A g k := by
    rw [hu _ (Nat.zero_le _), forcing_extension A hg hk]
    exact add_le_add le_rfl (forcing_le _ _ _)
  have hg₀ : u 0 ≤ v 0 + running A g 0 := by rw [hu _ (Nat.zero_le _), running_initial, add_zero]
  intro n hn hn'
  have hx := H10Growth.quadratic (v := u) (g := f) (lam := l) hθ hθ'.le
    (fun i => le_max_left _ _) (fun i => le_max_left _ _) (fun i => le_max_left _ _) hΛ
    (lag_bound (fun _ _ => le_max_left _ _) hl') (fun _ hk => h.row hk) step'
    (h.growth_mono hΛ) ((running_mono A g).const_add (v 0)) (h.growth_initial Λ) hg₀ hforce
    (fun j hj => h.small hj (h.row hj) (hτ _ hj)) (fun _ hj => h.envelope hΛ hj) n hn'
  rw [hu n hn', growth, min_eq_left hn', h.running_eq hn hn' hg] at hx
  exact hx

open Grid in
#print axioms quadratic

end NonLocalLib.Application.H10Continue
