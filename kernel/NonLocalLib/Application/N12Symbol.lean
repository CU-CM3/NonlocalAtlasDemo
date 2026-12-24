module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# N12 · stability of the eight-neighbor trigonometric symbol

Work directly with the two phases kh and ℓh. For the shear matrix
we bound the off-diagonal entry by the same quantity on both
diagonals. This avoids dividing by an entry that can vanish.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N12.Mode

open Real

def axial (p q : ℝ) := sin p * cos (q/2)^2
def diagonal (p q : ℝ) :=
  4 * sin (p/2)^2 + (1 - cos p * cos q) - sin p ^ 2 * cos (q/2)^4
def coupling (p q : ℝ) :=
  sin p * sin q * (1 - cos (p/2)^2 * cos (q/2)^2)

def bulk (p q a b : ℝ) :=
  axial p q ^ 2 * a^2 + 2 * axial p q * axial q p * a*b + axial q p ^ 2 * b^2
def shear (p q a b : ℝ) :=
  diagonal p q * a^2 + 2 * coupling p q * a*b + diagonal q p * b^2

theorem cos_sq (p : ℝ) : cos p ^ 2 ≤ 1 := by
  nlinarith [sin_sq_add_cos_sq p, sq_nonneg (sin p)]

theorem diag_floor (p q : ℝ) : 1 - cos p * cos q ≤ diagonal p q := by
  have h4 : cos (q/2)^4 ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left (cos_sq (q/2)) (sq_nonneg (cos (q/2))),cos_sq (q/2)]
  have sp : sin p = 2*sin (p/2)*cos (p/2) := by
    simpa only [mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)] using sin_two_mul (p/2)
  have h : sin p ^ 2 ≤ 4 * sin (p/2)^2 := by
    conv_lhs => rw [sp]
    nlinarith only [mul_le_mul_of_nonneg_left (cos_sq (p/2)) (sq_nonneg (sin (p/2)))]
  unfold diagonal
  linarith only [h,mul_le_mul_of_nonneg_left h4 (sq_nonneg (sin p))]

theorem abs_coupling (p q : ℝ) : |coupling p q| ≤ 1 - cos p * cos q := by
  have h : |sin p * sin q| ≤ 1 - cos p * cos q := by
    apply abs_le.mpr
    have hp := cos_le_one (p+q)
    have hm := cos_le_one (p-q)
    rw [cos_add] at hp
    rw [cos_sub] at hm
    constructor <;> linarith
  have hm := mul_le_mul (cos_sq (p/2)) (cos_sq (q/2)) (sq_nonneg _) zero_le_one
  have ha : |1 - cos (p/2)^2 * cos (q/2)^2| ≤ 1 := by
    apply abs_le.mpr
    have hz := mul_nonneg (sq_nonneg (cos (p/2))) (sq_nonneg (cos (q/2)))
    constructor <;> linarith
  unfold coupling
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) ha).trans h

theorem quadratic_nonnegative {a b c : ℝ} (ha : |b| ≤ a) (hc : |b| ≤ c) (x y : ℝ) :
    0 ≤ a*x^2 + 2*b*x*y + c*y^2 := by
  have h₁ := mul_le_mul_of_nonneg_right ha (sq_nonneg x)
  have h₂ := mul_le_mul_of_nonneg_right hc (sq_nonneg y)
  rcases le_total 0 b with h | h
  · rw [abs_of_nonneg h] at h₁ h₂
    linarith only [h₁,h₂,mul_nonneg h (sq_nonneg (x+y))]
  · rw [abs_of_nonpos h] at h₁ h₂
    linarith only [h₁,h₂,mul_nonneg (neg_nonneg.mpr h) (sq_nonneg (x-y))]

-- claim: N12-result-6@1
/-- Starting with the Fourier matrices in (72) and the following
display, both real symmetric quadratic forms are nonnegative on
every real mode, including points where a diagonal vanishes.
The sum with nonnegative bulk and shear coefficients is nonnegative.
The derivation of the Fourier transform is a separate step. -/
theorem energy (p q a b K G : ℝ) (hK : 0 ≤ K) (hG : 0 ≤ G) :
    0 ≤ bulk p q a b ∧ 0 ≤ shear p q a b ∧
    0 ≤ K * bulk p q a b + G * shear p q a b := by
  have h : 0 ≤ bulk p q a b := by
    unfold bulk
    linarith only [sq_nonneg (axial p q * a + axial q p * b)]
  have f := abs_coupling p q
  have j := diag_floor q p
  rw [mul_comm (cos q)] at j
  have g : 0 ≤ shear p q a b := quadratic_nonnegative
    (f.trans (diag_floor p q)) (f.trans j) a b
  exact ⟨h,g,add_nonneg (mul_nonneg hK h) (mul_nonneg hG g)⟩

#print axioms energy
end NonLocalLib.Application.N12.Mode
