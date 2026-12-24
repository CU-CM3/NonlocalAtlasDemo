module

public import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N16 · A spectral model for the regularity threshold

Theorem 2.2 (arXiv:1610.05558v2, p. 5) quotes a boundary regularity
theorem. The sequence calculation below separates the order of
interior inversion from decay of a boundary contribution. It does not
identify a spectral expansion for a smooth domain.
-/
@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16Regularity

def freq (n : ℕ) : ℝ := (↑(n + 1) : ℝ)
def regular (a : ℝ) (u : ℕ → ℝ) :=
  Summable (fun n => (freq n ^ a * u n) ^ 2)

lemma powerCriterion (p : ℝ) :
    (Summable fun n => freq n ^ p) ↔ p < -1 := by
  exact (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ p) 1).trans
    Real.summable_nat_rpow

lemma freq_pos (n : ℕ) : 0 < freq n := by unfold freq; positivity

lemma weight {s a : ℝ} (n : ℕ) :
    (freq n ^ a * freq n ^ (-s - 1)) ^ 2 = freq n ^ (2 * (a - s - 1)) := by
  rw [← Real.rpow_add (freq_pos n), ← Real.rpow_mul_natCast (freq_pos n).le]
  norm_num
  ring_nf

lemma gain {s a r : ℝ} {f u b : ℕ → ℝ} {C : ℝ}
    (hi : a ≤ 2 * s + r) (hb : a < s + 1 / 2)
    (hf : regular r f) (tail : ∀ n, |b n| ≤ C * freq n ^ (-s - 1))
    (decomp : ∀ n, u n = f n / freq n ^ (2 * s) + b n) :
    regular a u := by
  have hsum := (powerCriterion (2 * (a - s - 1))).mpr (by linarith)
  unfold regular at hf ⊢
  apply Summable.of_nonneg_of_le (fun n => sq_nonneg _)
    _ ((hf.mul_left 2).add (hsum.mul_left (2 * C ^ 2)))
  intro n
  have hw : 1 ≤ freq n := by unfold freq; simp
  have h₁ : (freq n ^ a * (f n / freq n ^ (2 * s))) ^ 2 ≤
      (freq n ^ r * f n) ^ 2 := by
    rw [mul_div_left_comm, ← Real.rpow_sub (freq_pos n)]
    refine sq_le_sq.mpr ?_
    rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (freq_pos _) _),
      abs_of_pos (Real.rpow_pos_of_pos (freq_pos _) _)]
    rw [mul_comm |f n|]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hw (show a - 2 * s ≤ r by linarith)) (abs_nonneg (f n))
  have h₂ : (freq n ^ a * b n) ^ 2 ≤ C ^ 2 * freq n ^ (2 * (a - s - 1)) := by
    rw [← weight, ← mul_pow]
    refine sq_le_sq.mpr ?_
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (freq_pos _) _)]
    refine (mul_le_mul_of_nonneg_left (tail n) (Real.rpow_nonneg (freq_pos n).le a)).trans ?_
    rw [mul_left_comm]
    exact le_abs_self _
  rw [decomp n, mul_add]
  nlinarith only [h₁, h₂, sq_nonneg
    (freq n ^ a * (f n / freq n ^ (2 * s)) - freq n ^ a * b n)]

-- claim: N16-t2-2@1
/-- The two branches of Theorem 2.2 in a one-dimensional spectral
model. Invert an order 2s multiplier and add coefficients bounded
by C k^(-1-s). The critical exponent really can fail in this class,
as the last assertion shows. The boundary decomposition and domain
Sobolev theorem require separate analysis. -/
theorem threshold {s r : ℝ} {f u b : ℕ → ℝ} {C : ℝ}
    (hf : regular r f) (tail : ∀ n, |b n| ≤ C * freq n ^ (-s - 1))
    (decomp : ∀ n, u n = f n / freq n ^ (2 * s) + b n) :
    (s + r < 1 / 2 → regular (2 * s + r) u) ∧
    (1 / 2 ≤ s + r → ∀ ε : ℝ, 0 < ε → regular (s + 1 / 2 - ε) u) ∧
    ¬regular (s + 1 / 2) (fun n => freq n ^ (-s - 1)) := by
  refine ⟨fun h => gain le_rfl (by linarith) hf tail decomp,
    fun h ε he => gain (by linarith) (by linarith) hf tail decomp, ?_⟩
  unfold regular
  simp_rw [weight]
  rw [powerCriterion]
  linarith

#print axioms threshold

end NonLocalLib.Application.N16Regularity
