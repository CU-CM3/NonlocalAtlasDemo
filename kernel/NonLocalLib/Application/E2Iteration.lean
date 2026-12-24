module

public import NonLocalLib.Kernel.EGHLevelIteration
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# E2 · Two different iterations for Harnack estimates

Di Castro, Kuusi and Palatucci, CVGMT manuscript (2014), PDF
pp. 2–3, 8, 19 and 23–24. The estimates below condition on the
interior room needed for the displayed nested-ball bounds.
-/

public section
namespace NonLocalLib.Application.E2Iteration
open NonLocalLib.Kernel.LevelIteration Real Filter Topology

-- claim: E2-t1-1@1
/-- Close the half-supremum inequality on nested radii from p. 19.
Y is the supremum on the nth ball. L is a small positive moment,
I the interior infimum and T the scaled negative tail. The nested-ball
inequality, boundedness on the outer ball and the small-moment weak
Harnack bound are required. This does not address the boundary limit. -/
theorem harnack {Y : ℕ → ℝ} {M B C L I T : ℝ}
    (hb : 1 ≤ B) (hg : B < 2) (hc : 0 ≤ C)
    (hL : 0 ≤ L) (hT : 0 ≤ T) (bound : ∀ n, Y n ≤ M)
    (iter : ∀ n, Y n ≤ Y (n+1)/2 + C * B^n * L + C*T)
    (weak : L ≤ C * (I + T)) :
    Y 0 ≤ (C * (C * (I + T) + T)) / (1 - B/2) := by
  have h := absorb (Y := Y) (q := 1/2) (b := B) (C := C * (L+T))
    (by positivity) (by linarith) (by norm_num) (by norm_num) (by linarith) bound (by
      intro n
      have h' := mul_le_mul_of_nonneg_left (one_le_pow₀ hb (n := n)) (mul_nonneg hc hT)
      linarith [iter n])
  rw [show (1:ℝ)/2 * B = B/2 by ring] at h
  exact h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add_left weak T) hc) (by linarith))

#print axioms harnack

-- claim: E2-t1-2@1
/-- Finite reverse-Hölder bootstrap, (5.12)–(5.14) with the ball
margin retained. For fixed target exponent t and Sobolev gain κ > 1,
stop when the backward exponent t κ^(-n) is below the available
small exponent. Each step has its own constant. The reverse-Hölder
and starting estimates are inputs. No uniformity at the boundary
of the nonnegative region is inferred. -/
theorem raise_exponent {t t₀ κ B : ℝ} (ht : 0 < t) (h0 : 0 < t₀)
    (hk : 1 < κ) (A : ℕ → ℝ → ℝ) (C : ℕ → ℝ)
    (hc : ∀ i, 0 ≤ C i)
    (step : ∀ i, ∀ q : ℝ, 0 < q → q ≤ t → A i q ≤ C i * A (i+1) (q/κ))
    (base : ∀ i, ∀ q : ℝ, 0 < q → q ≤ t₀ → A i q ≤ B) :
    ∃ n : ℕ, t * (κ⁻¹)^n ≤ t₀ ∧
      A 0 t ≤ (∏ i ∈ Finset.range n, C i) * B := by
  have hp := zero_lt_one.trans hk
  let q := fun n : ℕ => t * (κ⁻¹)^n
  have hq : ∀ n, 0 < q n := fun n => by unfold q; positivity
  have hle (n : ℕ) : q n ≤ t :=
    mul_le_of_le_one_right ht.le (pow_le_one₀ (inv_pos.mpr hp).le (inv_lt_one_of_one_lt₀ hk).le)
  have iter (n : ℕ) : A 0 t ≤ (∏ i ∈ Finset.range n, C i) * A n (q n) := by
    induction n with
    | zero => simp [q]
    | succ n ih =>
      rw [Finset.prod_range_succ, mul_assoc, show q (n+1) = q n / κ by
        simp only [q, pow_succ, div_eq_mul_inv, mul_assoc]]
      exact ih.trans (mul_le_mul_of_nonneg_left (step n _ (hq n) (hle n))
        (Finset.prod_nonneg fun i _ => hc i))
  have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.mpr hp).le
    (inv_lt_one_of_one_lt₀ hk)).const_mul t
  rw [mul_zero] at hz
  obtain ⟨n, hn⟩ := (hz.eventually (gt_mem_nhds h0)).exists
  exact ⟨n, hn.le, (iter n).trans (mul_le_mul_of_nonneg_left
    (base n _ (hq n) hn.le) (Finset.prod_nonneg fun i _ => hc i))⟩

#print axioms raise_exponent

-- claim: E2-t2-4@1
/-- Balance the two terms of (2.12) for positive local mean L and
tail T ≥ L. For p > 1 the loss exponent a is (p−1)n/(s p²).
This gives an explicit interpolated estimate after the adjustable
local bound has been proved. It does not define a tail for p = 1. -/
theorem balanced {U C L T a : ℝ} (ha : 0 < a) (hl : 0 < L) (ht : L ≤ T)
    (step : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → U ≤ C*δ*T + C*δ^(-a)*L) :
    U ≤ 2*C*T*(L/T)^((a+1)⁻¹) := by
  have hp := hl.trans_le ht
  have h₁ := div_pos hl hp
  have h₂ := (div_le_one hp).mpr ht
  let d := (L/T)^((a+1)⁻¹)
  have hd : 0 < d := rpow_pos_of_pos h₁ _
  have htop : d ≤ 1 := rpow_le_one h₁.le h₂ (by positivity)
  have eq : d^(a+1) = L/T := rpow_inv_rpow h₁.le (by positivity)
  rw [rpow_add hd, rpow_one, eq_div_iff hp.ne'] at eq
  refine (step d hd htop).trans_eq ?_
  rw [rpow_neg hd.le]
  change C*d*T + C*(d^a)⁻¹*L = 2*C*T*d
  rw [← eq]
  have nz := rpow_pos_of_pos hd a
  field_simp
  ring

#print axioms balanced

end NonLocalLib.Application.E2Iteration
