module

public import NonLocalLib.Kernel.FiniteDiffusion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Monotone memory differences and a space-time comparison principle

Each time row may vary independently. At a new maximum the memory term
dominates the oldest weight times the increment from the initial value.
This permits forcing that is singular near the initial time. Nonnegative
spatial rows and reactions may depend on the time level.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.MemoryStep
open Finset FiniteDiffusion

/-- Time level `n` uses the intervals numbered `0, …, n-1`. -/
def difference (A u : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range n, A k * (u (k+1) - u k)

/-- Summation by parts keeps all coefficients visible. -/
theorem rearrange (A u : ℕ → ℝ) (n : ℕ) :
    difference A u (n+1) = A 0 * (u (n+1) - u 0) +
      ∑ k ∈ range n, (A (k+1) - A k) * (u (n+1) - u (k+1)) := by
  let v := fun k => u (n+1) - u k
  have h (m : ℕ) : difference A u (m+1) + A m * v (m+1) =
      A 0 * v 0 + ∑ k ∈ range m, (A (k+1) - A k) * v (k+1) := by
    induction m with
    | zero =>
      simp only [difference, sum_range_succ, range_zero, sum_empty, v]
      ring
    | succ m ih =>
      rw [sum_range_succ, ← add_assoc, ← ih]
      unfold difference v
      rw [sum_range_succ _ (m+1)]
      ring
  simpa only [v, sub_self, mul_zero, add_zero] using h n

theorem at_new_max {A u : ℕ → ℝ} {n : ℕ} (hn : 0 < n)
    (ha : ∀ k, k+1 < n → A k ≤ A (k+1)) (hu : ∀ k ≤ n, u k ≤ u n) :
    A 0 * (u n - u 0) ≤ difference A u n := by
  obtain _ | n := n
  · exact (lt_irrefl _ hn).elim
  rw [rearrange]
  refine le_add_of_nonneg_right (sum_nonneg fun k hk => ?_)
  have hk' := mem_range.mp hk
  exact mul_nonneg (sub_nonneg.mpr (ha k (Nat.succ_lt_succ hk')))
    (sub_nonneg.mpr (hu _ (Nat.succ_le_succ hk'.le)))

variable {X : Type*} [Fintype X]

/-- Positive spatial sign: `Dₜ u - diffusion u + c u`. -/
def residual (A : ℕ → ℕ → ℝ) (w : ℕ → X → X → ℝ)
    (c u : ℕ → X → ℝ) (n : ℕ) (x : X) : ℝ :=
  difference (A n) (fun k => u k x) n - diffusion (w n) (u n) x + c n x * u n x

variable {A : ℕ → ℕ → ℝ} {w : ℕ → X → X → ℝ} {c u : ℕ → X → ℝ}
  {N : ℕ} {s : Set X} {B R : ℝ}

theorem upper (hw : ∀ n i j, 0 ≤ w n i j) (hc : ∀ n i, 0 ≤ c n i)
    (hp : ∀ n, 0 < n → n ≤ N → 0 < A n 0)
    (ha : ∀ n, 0 < n → n ≤ N → ∀ k, k+1 < n → A n k ≤ A n (k+1))
    (hb : 0 ≤ B) (hr : 0 ≤ R) (h0 : ∀ i, u 0 i ≤ B)
    (he : ∀ n ≤ N, ∀ i ∉ s, u n i ≤ B + R)
    (hf : ∀ n, 0 < n → n ≤ N → ∀ i ∈ s, residual A w c u n i ≤ A n 0 * R) :
    ∀ n ≤ N, ∀ i, u n i ≤ B + R := by
  intro n hn i
  by_contra! high
  let G := range (N+1) ×ˢ (univ : Finset X)
  have hG (k) (hk : k ≤ N) (x : X) : (k,x) ∈ G :=
    mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hk), mem_univ x⟩
  obtain ⟨⟨m,j⟩, hj, hmax⟩ :=
    G.exists_max_image (fun z => u z.1 z.2) ⟨(n,i), hG n hn i⟩
  have hm : m ≤ N := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hj).1)
  have htop : B + R < u m j := high.trans_le (hmax (n,i) (hG n hn i))
  have hm0 : 0 < m := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at htop
    exact htop.not_ge ((h0 j).trans (le_add_of_nonneg_right hr))
  have hjs : j ∈ s := by
    by_contra h
    exact htop.not_ge (he m hm j h)
  have ht := at_new_max (u := fun k => u k j) hm0 (ha m hm0 hm)
    (fun k hk => hmax (k,j) (hG k (hk.trans hm) j))
  have hd := FiniteDiffusion.at_max (hw m) (u := u m) (i := j)
    (fun x => hmax (m,x) (hG m hm x))
  have hreact := mul_nonneg (hc m j) ((add_nonneg hb hr).trans htop.le)
  have hinc : R < u m j - u 0 j := by linarith only [htop, h0 j]
  have hl := hf m hm0 hm j hjs
  unfold residual at hl
  linarith only [hl, ht, hd, hreact, mul_lt_mul_of_pos_left hinc (hp m hm0 hm)]

theorem bound (hw : ∀ n i j, 0 ≤ w n i j) (hc : ∀ n i, 0 ≤ c n i)
    (hp : ∀ n, 0 < n → n ≤ N → 0 < A n 0)
    (ha : ∀ n, 0 < n → n ≤ N → ∀ k, k+1 < n → A n k ≤ A n (k+1))
    (hb : 0 ≤ B) (hr : 0 ≤ R) (h0 : ∀ i, |u 0 i| ≤ B)
    (he : ∀ n ≤ N, ∀ i ∉ s, |u n i| ≤ B + R)
    (hf : ∀ n, 0 < n → n ≤ N → ∀ i ∈ s, |residual A w c u n i| ≤ A n 0 * R) :
    ∀ n ≤ N, ∀ i, |u n i| ≤ B + R := by
  have plus := upper hw hc hp ha hb hr (u := u) (s := s)
    (fun i => (le_abs_self _).trans (h0 i))
    (fun n hn i hi => (le_abs_self _).trans (he n hn i hi))
    (fun n hn hN i hi => (le_abs_self _).trans (hf n hn hN i hi))
  have neg (n) (i : X) : residual A w c (fun k x => -u k x) n i = -residual A w c u n i := by
    have h : difference (A n) (fun k => -u k i) n = -difference (A n) (fun k => u k i) n := by
      rw [difference, difference, ← sum_neg_distrib]
      apply sum_congr rfl
      intro k _
      ring
    rw [residual, residual, h, FiniteDiffusion.neg (w n) (u n) i]
    ring
  have minus := upper hw hc hp ha hb hr (u := fun k x => -u k x) (s := s)
    (fun i => (neg_le_abs _).trans (h0 i))
    (fun n hn i hi => (neg_le_abs _).trans (he n hn i hi))
    (fun n hn hN i hi => by rw [neg]; exact (neg_le_abs _).trans (hf n hn hN i hi))
  intro n hn i
  exact abs_le.mpr ⟨neg_le.mp (minus n hn i), plus n hn i⟩

end NonLocalLib.Kernel.MemoryStep
