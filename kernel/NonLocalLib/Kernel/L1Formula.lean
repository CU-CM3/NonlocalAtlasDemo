module

public import NonLocalLib.Kernel.MemoryStep
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# L1 discretization of the Caputo derivative

Increasing time nodes suffice. A mean-value argument covers even the
last interval whose right endpoint is singular for the derivative. The
stability constant is independent of adjacent mesh ratios.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.L1Formula
open Set Real MemoryStep

def gain (α : ℝ) : ℝ := Gamma (2 - α) / (1 - α)

/-- Average kernel over the interval from node `k` to node `k+1`. -/
def weight (α : ℝ) (t : ℕ → ℝ) (n k : ℕ) : ℝ :=
  ((t n - t k) ^ (1-α) - (t n - t (k+1)) ^ (1-α)) /
    (t (k+1) - t k) / Gamma (2 - α)

variable {α : ℝ} {t : ℕ → ℝ} {n k N : ℕ}

theorem gain_pos (ha : α < 1) : 0 < gain α :=
  div_pos (Gamma_pos_of_pos (by linarith)) (sub_pos.mpr ha)

theorem mean_value (ha : α < 1) (hk : t k < t (k+1)) (hn : t (k+1) ≤ t n) :
    ∃ z ∈ Ioo (t k) (t (k+1)), weight α t n k = (t n - z) ^ (-α) / gain α := by
  let f := fun y : ℝ => -((t n - y) ^ (1-α))
  let g := fun y : ℝ => (1-α) * (t n - y) ^ (-α)
  have hc : Continuous f := ((continuous_const.sub continuous_id).rpow_const
    (fun _ => Or.inr (sub_nonneg.mpr ha.le))).neg
  have hd (y) (hy : y ∈ Ioo (t k) (t (k+1))) : HasDerivAt f (g y) y := by
    have hy' : t n - y ≠ 0 := (sub_pos.mpr (hy.2.trans_le hn)).ne'
    have h := (((hasDerivAt_const y (t n)).sub (hasDerivAt_id' y)).rpow_const
      (p := 1 - α) (Or.inl hy')).neg
    rw [show 1 - α - 1 = -α by ring] at h
    convert h using 1
    unfold g
    simp only [Pi.sub_apply]
    ring
  obtain ⟨z, hz, h⟩ := exists_hasDerivAt_eq_slope f g hk hc.continuousOn hd
  unfold f g at h
  rw [neg_sub_neg] at h
  refine ⟨z, hz, ?_⟩
  rw [weight, ← h, gain, div_div_eq_mul_div]
  ring

theorem increasing (ha : 0 < α) (ha' : α < 1)
    (ht : ∀ i j, i < j → j ≤ n → t i < t j)
    (hk : k+1 < n) : weight α t n k ≤ weight α t n (k+1) := by
  have h1 := ht k (k+1) (Nat.lt_succ_self _) hk.le
  have h2 := ht (k+1) (k+2) (Nat.lt_succ_self _) hk
  have h3 : t (k+2) ≤ t n := by
    rcases eq_or_lt_of_le (show k+2 ≤ n from hk) with h | h
    · rw [h]
    · exact (ht _ _ h le_rfl).le
  obtain ⟨x, hx, he⟩ := mean_value ha' h1 (h2.le.trans h3)
  obtain ⟨y, hy, he'⟩ := mean_value ha' h2 h3
  rw [he, he']
  exact div_le_div_of_nonneg_right (rpow_le_rpow_of_nonpos
    (sub_pos.mpr (hy.2.trans_le h3)) (sub_le_sub_left (hx.2.trans hy.1).le _)
    (neg_nonpos.mpr ha.le)) (gain_pos ha').le

theorem oldest (ha : 0 < α) (ha' : α < 1)
    (ht : ∀ i j, i < j → j ≤ n → t i < t j) (ht0 : t 0 = 0) (hn : 0 < n) :
    (t n) ^ (-α) / gain α ≤ weight α t n 0 := by
  have h : t 1 ≤ t n := by
    rcases eq_or_lt_of_le (show 1 ≤ n from hn) with h | h
    · rw [h]
    · exact (ht _ _ h le_rfl).le
  obtain ⟨z, hz, he⟩ := mean_value ha' (ht 0 1 (by decide) hn) h
  rw [he]
  have hz0 : 0 ≤ z := ht0 ▸ hz.1.le
  exact div_le_div_of_nonneg_right (rpow_le_rpow_of_nonpos
    (sub_pos.mpr (hz.2.trans_le h)) (sub_le_self _ hz0) (neg_nonpos.mpr ha.le))
    (gain_pos ha').le

/-- Weighted residual estimate, allowing the source to grow as `t^(-α)`.
Time, spatial nodes, initial and boundary errors are all included. -/
theorem bound {X : Type*} [Fintype X] {s : Set X}
    {w : ℕ → X → X → ℝ} {c u : ℕ → X → ℝ} {B E : ℝ}
    (ha : 0 < α) (ha' : α < 1) (ht0 : t 0 = 0)
    (ht : ∀ i j, i < j → j ≤ N → t i < t j)
    (hw : ∀ n i j, 0 ≤ w n i j) (hc : ∀ n i, 0 ≤ c n i)
    (hb : 0 ≤ B) (he : 0 ≤ E) (h0 : ∀ i, |u 0 i| ≤ B)
    (hbdy : ∀ n ≤ N, ∀ i ∉ s, |u n i| ≤ B)
    (hf : ∀ n, 0 < n → n ≤ N → ∀ i ∈ s,
      (t n) ^ α * |residual (weight α t) w c u n i| ≤ E) :
    ∀ n ≤ N, ∀ i, |u n i| ≤ B + gain α * E := by
  have hg := gain_pos ha'
  have hr := mul_nonneg hg.le he
  have hp (n) (hn : 0 < n) (hN : n ≤ N) : 0 < t n := ht0 ▸ ht 0 n hn hN
  have hsub (n) (hN : n ≤ N) : ∀ i j, i < j → j ≤ n → t i < t j :=
    fun i j hij hj => ht i j hij (hj.trans hN)
  apply MemoryStep.bound hw hc (A := weight α t) (s := s) _ _ hb hr h0
    (fun n hn i hi => (hbdy n hn i hi).trans (le_add_of_nonneg_right hr))
  · intro n hn hN i hi
    have hn' := hp n hn hN
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (oldest ha ha' (hsub n hN) ht0 hn) hr)
    rw [rpow_neg hn'.le]
    have hpos := rpow_pos_of_pos hn' α
    field_simp
    simpa only [mul_comm] using hf n hn hN i hi
  · intro n hn hN
    exact (div_pos (rpow_pos_of_pos (hp n hn hN) _) hg).trans_le
      (oldest ha ha' (hsub n hN) ht0 hn)
  · exact fun n _ hN _ hk => increasing ha ha' (hsub n hN) hk

end NonLocalLib.Kernel.L1Formula
