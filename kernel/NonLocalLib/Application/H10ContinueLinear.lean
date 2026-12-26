module

public import NonLocalLib.Application.H10ContinueQuadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# H10 · Fractional Grönwall inequality for linear data

Theorem 3.2 of Liao, McLean and Zhang, arXiv:1803.09879v3, pp. 12–13.
The two signs of the coefficient sequence give different bounds.
In particular the nonpositive case does not use a small-step condition.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H10Continue
open Finset Real NonLocalLib.Kernel.MemoryStep NonLocalLib.Application.H10

variable {α πA ρ Λ θ : ℝ} {A : ℕ → ℕ → ℝ} {s v g lam : ℕ → ℝ} {N n : ℕ}

/-- One row followed by the complementary weights. B bounds all
unknowns used in the memory terms up to each successive time. -/
theorem Grid.linear_row (h : Grid α πA ρ s A N) (hθ : 0 ≤ θ) (hθ' : θ < 1)
    (hv : ∀ k ≤ N, 0 ≤ v k) (hl : ∀ i < N, 0 ≤ lam i)
    (hs : (∑ i ∈ range N, lam i) ≤ Λ)
    (step : ∀ j < N, difference (A (j+1)) v (j+1) ≤
      (∑ k ∈ range (j+1), lam (j-k) * blend θ v k) + g (j+1))
    (hn : n ≤ N) (B : ℕ → ℝ) (hB : ∀ j < n, ∀ k ≤ j+1, v k ≤ B j) :
    v n ≤ v 0 + forcing A g n + Λ * ∑ j ∈ range n, inverse A n j * B j := by
  have hrow (j : ℕ) (hj : j < n) :
      difference (A (j+1)) v (j+1) ≤ g (j+1) + Λ * B j := by
    have hj' := hj.trans_le hn
    have hB₀ := (hv 0 (Nat.zero_le _)).trans (hB j hj 0 (Nat.zero_le _))
    refine (step j hj').trans ?_
    rw [add_comm]
    refine add_le_add le_rfl ?_
    have hb (k : ℕ) (hk : k ∈ range (j+1)) : blend θ v k ≤ B j := by
      have hk' := mem_range.mp hk
      unfold blend
      linarith only [mul_le_mul_of_nonneg_left (hB j hj (k+1) (by omega))
          (sub_nonneg.mpr hθ'.le),
        mul_le_mul_of_nonneg_left (hB j hj k (by omega)) hθ]
    calc
      _ ≤ ∑ k ∈ range (j+1), lam (j-k) * B j :=
        sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hb k hk) (hl _ (by omega))
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (lag_bound hl hs j hj') hB₀
  have hx := sum_le_sum (s := range n) fun j hj =>
    mul_le_mul_of_nonneg_left (hrow j (mem_range.mp hj)) ((h.row hn).nonneg j)
  rw [(h.row hn).recover] at hx
  have he : (∑ j ∈ range n, inverse A n j * (g (j+1) + Λ * B j)) =
      forcing A g n + Λ * ∑ j ∈ range n, inverse A n j * B j := by
    rw [forcing, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [he] at hx
  linarith only [hx]

theorem Grid.linear_growth (h : Grid α πA ρ s A N) (hθ : 0 ≤ θ) (hθ' : θ < 1)
    (hv : ∀ k ≤ N, 0 ≤ v k) (hg : ∀ i, 0 < i → i ≤ N → 0 ≤ g i)
    (hl : ∀ i < N, 0 ≤ lam i) (hs : (∑ i ∈ range N, lam i) ≤ Λ)
    (hτ : ∀ j < N, (s (j+1)-s j)^α * 2 * πA * Gamma (2-α) * Λ ≤ 1)
    (step : ∀ j < N, difference (A (j+1)) v (j+1) ≤
      (∑ k ∈ range (j+1), lam (j-k) * blend θ v k) + g (j+1)) :
    ∀ n, ∀ hn : 0 < n, n ≤ N →
      v n ≤ 2 * mittagLeffler α (2 * max 1 ρ * πA * Λ * (s n)^α) *
        (v 0 + maxForcing A g hn) := by
  let F := growth α πA ρ Λ s N
  let G := fun n => v 0 + running A g n
  have hΛ : 0 ≤ Λ := (sum_nonneg (fun i hi => hl i (mem_range.mp hi))).trans hs
  have fm : Monotone F := h.growth_mono hΛ
  have gm : Monotone G := (running_mono A g).const_add _
  have hf : 1 ≤ F 0 := h.growth_initial _
  have hg₀ : G 0 = v 0 := by simp [G, running_initial]
  have hF (k : ℕ) : 0 ≤ F k := (zero_le_one.trans hf).trans (fm (Nat.zero_le _))
  have hG (k : ℕ) : 0 ≤ G k :=
    (hg₀.symm ▸ hv 0 (Nat.zero_le _) : 0 ≤ G 0).trans (gm (Nat.zero_le _))
  have aux (m : ℕ) : m ≤ N → v m ≤ F m * G m := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      cases m with
      | zero => exact hg₀.ge.trans (le_mul_of_one_le_left (hG 0) hf)
      | succ j =>
        by_contra! hbad
        have hpos := (mul_nonneg (hF _) (hG _)).trans_lt hbad
        let B := fun i => if i < j then F (i+1) * G (j+1) else v (j+1)
        have hB (i : ℕ) (hi : i < j+1) (k : ℕ) (hk : k ≤ i+1) : v k ≤ B i := by
          unfold B
          split
          · exact (ih k (by omega) (by omega)).trans
              (mul_le_mul (fm hk) (gm (by omega)) (hG _) (hF _))
          · rcases (show k ≤ j+1 by omega).eq_or_lt with e | e
            · rw [e]
            · exact ((ih k e (by omega)).trans
                (mul_le_mul (fm e.le) (gm e.le) (hG _) (hF _))).trans hbad.le
        have hx := h.linear_row hθ hθ' hv hl hs step hm B hB
        have he : (∑ i ∈ range (j+1), inverse A (j+1) i * B i) =
            (∑ i ∈ range j, inverse A (j+1) i * F (i+1)) * G (j+1) +
            inverse A (j+1) j * v (j+1) := by
          rw [sum_range_succ, sum_mul]
          congr 1
          · exact sum_congr rfl fun i hi => by simp [B, mem_range.mp hi, mul_assoc]
          · simp [B]
        rw [he] at hx
        have hg₁ : v 0 + forcing A g (j+1) ≤ G (j+1) :=
          add_le_add le_rfl (forcing_le _ _ _)
        have hen : 2 * (1 + Λ * ∑ i ∈ range j, inverse A (j+1) i * F (i+1)) ≤ F (j+1) :=
          h.envelope hΛ hm
        linarith only [hx, hbad, hg₁,
          mul_le_mul_of_nonneg_right (h.small hm (h.row hm) (hτ j hm)) hpos.le,
          mul_le_mul_of_nonneg_right hen (hG (j+1))]
  intro n hn hn'
  have hx := aux n hn'
  unfold F G growth at hx
  rw [min_eq_left hn', h.running_eq hn hn' hg] at hx
  exact hx

theorem Grid.linear_nonpositive (h : Grid α πA ρ s A N) (hθ : 0 ≤ θ) (hθ' : θ < 1)
    (hv : ∀ k ≤ N, 0 ≤ v k) (hg : ∀ i, 0 < i → i ≤ N → 0 ≤ g i)
    (hl : ∀ i < N, lam i ≤ 0)
    (step : ∀ j < N, difference (A (j+1)) v (j+1) ≤
      (∑ k ∈ range (j+1), lam (j-k) * blend θ v k) + g (j+1)) :
    ∀ n, ∀ hn : 0 < n, n ≤ N →
      v n ≤ v 0 + forcing A g n ∧
      v 0 + forcing A g n ≤ v 0 + πA * Gamma (1-α) * largest α s g hn := by
  intro n hn hn'
  constructor
  · apply (h.row hn').compare
    intro j hj
    refine (step j (hj.trans_le hn')).trans (add_le_of_nonpos_left (sum_nonpos fun k hk => ?_))
    have hk' := mem_range.mp hk
    exact mul_nonpos_of_nonpos_of_nonneg (hl _ (by omega))
      (add_nonneg (mul_nonneg (sub_nonneg.mpr hθ'.le) (hv _ (by omega)))
        (mul_nonneg hθ (hv _ (by omega))))
  · have hmax : largest α s (fun i => max 0 (g i)) hn = largest α s g hn := by
      apply sup'_congr _ rfl
      intro i hi
      exact congrArg (_ * ·) (max_eq_right
        (hg _ (Nat.succ_pos _) ((mem_range.mp hi).trans_le hn')))
    rw [← forcing_extension A hg hn', ← hmax]
    exact add_le_add le_rfl
      (column_estimate h.order h.subunit h.factor hn
        (fun i j hij hj => h.increasing i j hij (hj.trans hn')) h.initial
        (fun _ => le_max_left _ _) (fun j hj => h.lower j (hj.trans_le hn') 0 (Nat.zero_le _))
        (h.row hn'))

-- claim: H10-t3-2@1
/-- Theorem 3.2 for the linear recurrence (3.12). For nonnegative
coefficients one gets (3.2) with the same mesh and step conditions as
in Theorem 3.1. For nonpositive coefficients one gets both inequalities
of (3.13) directly, without a bound on the maximum step. -/
theorem Grid.linear (h : Grid α πA ρ s A N) (hθ : 0 ≤ θ) (hθ' : θ < 1)
    (hv : ∀ k ≤ N, 0 ≤ v k) (hg : ∀ i, 0 < i → i ≤ N → 0 ≤ g i)
    (step : ∀ j < N, difference (A (j+1)) v (j+1) ≤
      (∑ k ∈ range (j+1), lam (j-k) * blend θ v k) + g (j+1)) :
    ((∀ i < N, 0 ≤ lam i) → ∀ Λ : ℝ, (∑ i ∈ range N, lam i) ≤ Λ →
      (∀ j < N, (s (j+1)-s j)^α * 2 * πA * Gamma (2-α) * Λ ≤ 1) →
      ∀ n, ∀ hn : 0 < n, n ≤ N →
        v n ≤ 2 * mittagLeffler α (2 * max 1 ρ * πA * Λ * (s n)^α) *
          (v 0 + maxForcing A g hn)) ∧
    ((∀ i < N, lam i ≤ 0) → ∀ n, ∀ hn : 0 < n, n ≤ N →
      v n ≤ v 0 + forcing A g n ∧
      v 0 + forcing A g n ≤ v 0 + πA * Gamma (1-α) * largest α s g hn) :=
  ⟨fun hl _ hs hτ => h.linear_growth hθ hθ' hv hg hl hs hτ step,
    fun hl => h.linear_nonpositive hθ hθ' hv hg hl step⟩

open Grid in
#print axioms linear

end NonLocalLib.Application.H10Continue
