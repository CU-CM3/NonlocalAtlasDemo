module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# M1 · Bounds suggested by the steady profiles and energy fits

Models for Section 5 of the archived manuscript. The Gaussian row
mass is taken from (5.2), and Table 5.1 is treated as rounded data.
No profile or fitting computation is rerun.
-/

@[expose] public section

noncomputable section

namespace NonLocalLib.Application.M1Profiles

-- claim: M1-result-8@1
/-- Steady profile model for Example 5.2. Assume the constant chemical
potential equation and Lipschitz control of the convolution. In the
strict regime δ < 2ε the cubic term gives a lower bound on the distance
between two points whose phase values differ by at least 2a. This
bound need not be the actual width and no relaxation time is inferred. -/
theorem width (u J : ℝ → ℝ) (δ ε c K a : ℝ) (hd : 0 < δ)
    (he : δ < 2 * ε) (ha : 0 < a) (hk : 0 < K)
    (steady : ∀ x, u x ^ 3 + (ε ^ 2 * (4 / δ ^ 2) - 1) * u x - ε ^ 2 * J x = c)
    (lip : ∀ x y, |J x - J y| ≤ K * |x - y|)
    (x y : ℝ) (hx : u x ≤ -a) (hy : a ≤ u y) :
    2 * a * (a ^ 2 + (ε ^ 2 * (4 / δ ^ 2) - 1)) / (ε ^ 2 * K) ≤ |x - y| := by
  have he' : 0 < ε := by linarith
  have hb : 0 < ε ^ 2 * (4 / δ ^ 2) - 1 := by
    rw [sub_pos, ← mul_div_assoc, lt_div_iff₀ (by positivity)]
    nlinarith [mul_pos (sub_pos.mpr he) (show 0 < 2 * ε + δ by positivity)]
  have h1 := pow_le_pow_left₀ ha.le hy 3
  have h2 := pow_le_pow_left₀ ha.le (show a ≤ -u x by linarith) 3
  have h3 := mul_le_mul_of_nonneg_left (show 2 * a ≤ u y - u x by linarith) hb.le
  have h4 := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (lip x y)) (sq_nonneg ε)
  rw [div_le_iff₀ (by positivity)]
  linarith only [h1, h2, h3, h4, steady x, steady y]

#print axioms width

/-- A displayed entry at three decimals is modeled with a half-unit
rounding uncertainty in the third place. -/
def rounded (x v : ℝ) := |x - v| ≤ 0.0005

-- claim: M1-result-9@1
/-- Table 5.1 for δ = ε and N = 512. For the seven reported log-log
slopes in descending ε order, nearest-digit uncertainty implies that
each lies within 0.0072 of −1/3 and their mean within 0.0031. This
checks arithmetic proximity only. It cannot establish a power law. -/
theorem exponents (a b c d e f g : ℝ) (ha : rounded a (-0.331))
    (hb : rounded b (-0.333)) (hc : rounded c (-0.337)) (hd : rounded d (-0.340))
    (he : rounded e (-0.335)) (hf : rounded f (-0.336)) (hg : rounded g (-0.339)) :
    (∀ x ∈ [a,b,c,d,e,f,g], |x + 1/3| < 0.0072) ∧
      |(a+b+c+d+e+f+g)/7 + 1/3| < 0.0031 := by
  simp only [rounded, abs_le] at ha hb hc hd he hf hg
  constructor
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [abs_lt] <;> constructor <;> linarith
  · rw [abs_lt]
    constructor <;> linarith

#print axioms exponents

end NonLocalLib.Application.M1Profiles
