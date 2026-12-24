module

public import NonLocalLib.Application.H10
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H10 · Positive growth in a quadratic memory inequality

Related model of arXiv:1803.09879v3, Theorem 3.1, PDF pp. 9–11.
The retrieved file differs in checksum from the archived version.
As in H10, complementary rows act on increments indexed from zero.
-/

public section
namespace NonLocalLib.Application.H10Growth
open NonLocalLib.Application.H10 NonLocalLib.Kernel.MemoryStep NonLocalLib.Kernel.ComplementaryWeights Finset

variable {θ Λ : ℝ} {v g lam F G : ℕ → ℝ} {P A : ℕ → ℕ → ℝ} {N : ℕ}

/-- Convex offsets inherit both nonnegativity and a running bound. -/
theorem between {k : ℕ} {M : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hv : ∀ i, 0 ≤ v i) (h : ∀ i ≤ k+1, v i ≤ M) :
    0 ≤ blend θ v k ∧ blend θ v k ≤ M := by
  unfold blend
  have ha := sub_nonneg.mpr hθ'
  refine ⟨add_nonneg (mul_nonneg ha (hv _)) (mul_nonneg hθ (hv _)), ?_⟩
  linarith [mul_le_mul_of_nonneg_left (h _ le_rfl) ha,
    mul_le_mul_of_nonneg_left (h k (by omega)) hθ]

/-- Apply one inverse row to the quadratic recurrence. A common
bound V applies to the entire past, while B j may be sharper
at step j+1. This separates the latest term before absorption. -/
theorem recover {n : ℕ} {p B : ℕ → ℝ} {V : ℝ}
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hv : ∀ i, 0 ≤ v i) (hg : ∀ i, 0 ≤ g i) (hl : ∀ i, 0 ≤ lam i)
    (hV : 0 ≤ V) (hM : ∀ i ≤ n, v i ≤ V)
    (hB : ∀ j < n, ∀ i ≤ j+1, v i ≤ B j)
    (hlam : ∀ j < n, (∑ k ∈ range (j+1), lam (j-k)) ≤ Λ)
    (hp : Row A n p)
    (step : ∀ j < n, difference (A (j+1)) (fun k => (v k)^2) (j+1) ≤
      (∑ k ∈ range (j+1), lam (j-k) * (blend θ v k)^2) + blend θ v j * g (j+1)) :
    (v n)^2 ≤ V * (v 0 + (∑ j ∈ range n, p j * g (j+1)) +
      Λ * ∑ j ∈ range n, p j * B j) := by
  have hrow (j : ℕ) (hj : j < n) :
      difference (A (j+1)) (fun k => (v k)^2) (j+1) ≤
        V * (g (j+1) + Λ * B j) := by
    have hb := (hv 0).trans (hB j hj 0 (Nat.zero_le _))
    have H (k : ℕ) (hk : k ∈ range (j+1)) :
        lam (j-k) * (blend θ v k)^2 ≤ lam (j-k) * (V * B j) := by
      have hk' := mem_range.mp hk
      have a := between (k := k) hθ hθ' hv (M := V) (fun i hi => hM i (by omega))
      have b := between (k := k) hθ hθ' hv (M := B j) (fun i hi => hB j hj i (by omega))
      rw [sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul a.2 b.2 a.1 hV) (hl _)
    have hx := sum_le_sum H
    rw [← Finset.sum_mul] at hx
    have ha := between (k := j) hθ hθ' hv (M := V) (fun i hi => hM i (by omega))
    exact (step j hj).trans (by
      linarith [mul_le_mul_of_nonneg_right (hlam j hj) (mul_nonneg hV hb),
        mul_le_mul_of_nonneg_right ha.2 (hg (j+1))])
  have hv₀ : (v 0)^2 ≤ V * v 0 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hM 0 (Nat.zero_le _)) (hv _)
  have h := sum_le_sum (s := range n) (fun j hj =>
    mul_le_mul_of_nonneg_left (hrow j (mem_range.mp hj)) (hp.nonneg j))
  rw [hp.recover (fun k => (v k)^2)] at h
  have H : (∑ j ∈ range n, p j * (V * (g (j+1) + Λ * B j))) =
      V * ((∑ j ∈ range n, p j * g (j+1)) + Λ * ∑ j ∈ range n, p j * B j) := by
    rw [Finset.mul_sum, ← sum_add_distrib, Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [H] at h
  linarith

-- claim: H10-t3-1@1
/-- The comparison induction for (3.2). F models twice the
Mittag-Leffler envelope and G the initial value plus the running
maximum of the complementary forcing sum. Assume the row identity,
the envelope estimate from Lemma 2.3, and the step-size bound in
its last-row form. The history recovery, treatment of the offset,
absorption of the latest square and induction are proved here.
Verification of these hypotheses for a particular grid is separate. -/
theorem quadratic (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hv : ∀ i, 0 ≤ v i) (hg : ∀ i, 0 ≤ g i) (hl : ∀ i, 0 ≤ lam i)
    (_hΛ : 0 ≤ Λ)
    (hlam : ∀ j < N, (∑ k ∈ range (j+1), lam (j-k)) ≤ Λ)
    (rows : ∀ n ≤ N, Row A n (P n))
    (step : ∀ j < N, difference (A (j+1)) (fun k => (v k)^2) (j+1) ≤
      (∑ k ∈ range (j+1), lam (j-k) * (blend θ v k)^2) + blend θ v j * g (j+1))
    (fmono : Monotone F) (gmono : Monotone G)
    (hF : 1 ≤ F 0) (hG : v 0 ≤ G 0)
    (force : ∀ n ≤ N, v 0 + (∑ j ∈ range n, P n j * g (j+1)) ≤ G n)
    (small : ∀ n < N, Λ * P (n+1) n ≤ 1/2)
    (env : ∀ n < N, 2*(1 + Λ * ∑ j ∈ range n, P (n+1) j * F (j+1)) ≤ F (n+1)) :
    ∀ n ≤ N, v n ≤ F n * G n := by
  have hnF (i : ℕ) := (zero_le_one.trans hF).trans (fmono (Nat.zero_le i))
  have hnG (i : ℕ) := ((hv _).trans hG).trans (gmono (Nat.zero_le i))
  have mono {i j : ℕ} (h : i ≤ j) : F i * G i ≤ F j * G j :=
    mul_le_mul (fmono h) (gmono h) (hnG i) (hnF j)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    cases n with
    | zero => exact hG.trans (le_mul_of_one_le_left (hnG _) hF)
    | succ n =>
      by_contra! hvn
      have hpos := (mul_nonneg (hnF _) (hnG _)).trans_lt hvn
      have hmax (i : ℕ) (hi : i ≤ n+1) : v i ≤ v (n+1) := by
        rcases hi.eq_or_lt with hi|hi
        · rw [hi]
        · exact ((ih i hi (by omega)).trans (mono hi.le)).trans hvn.le
      let B := fun j => if j < n then F (j+1) * G (n+1) else v (n+1)
      have hist (j : ℕ) (hj : j < n+1) (i : ℕ) (hi : i ≤ j+1) : v i ≤ B j := by
        unfold B
        split
        · exact (ih i (by omega) (by omega)).trans (mul_le_mul
            (fmono hi) (gmono (by omega)) (hnG i) (hnF _))
        · exact hmax i (by omega)
      have h := recover hθ hθ' hv hg hl hpos.le hmax hist
        (fun j hj => hlam j (by omega)) (rows _ hn) (fun j hj => step j (by omega))
      have he : (∑ j ∈ range (n+1), P (n+1) j * B j) =
          (∑ j ∈ range n, P (n+1) j * F (j+1)) * G (n+1) + P (n+1) n * v (n+1) := by
        rw [sum_range_succ, Finset.sum_mul]
        congr 1
        · exact sum_congr rfl fun j hj => by simp [B, mem_range.mp hj, mul_assoc]
        · simp [B]
      rw [he, sq] at h
      have hd := (mul_le_mul_iff_right₀ hpos).mp h
      linarith [force _ hn, mul_le_mul_of_nonneg_right (small n hn) hpos.le,
        mul_le_mul_of_nonneg_right (env n hn) (hnG (n+1))]

#print axioms quadratic

end NonLocalLib.Application.H10Growth
