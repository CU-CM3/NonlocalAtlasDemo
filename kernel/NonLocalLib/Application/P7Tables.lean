module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# P7 · Robust finite comparisons for Tables 2 and 3

Numerical arithmetic models. Each input may vary by half a unit
of the last printed digit. Errors use a fixed common reference in
each table, not an unknown exact solution.
-/

@[expose] public section

noncomputable section

namespace NonLocalLib.Application.P7Tables

-- claim: P7-result-6@1
/-- Table 2 at 43 μs, damage errors expressed in units of 10⁻⁵.
The two successive ratios to the preceding error are below 0.77 and
0.72 under nearest-digit rounding. This finite comparison cannot fix
the load discrepancy between the figure and the table caption or prove
convergence of the failure law as the interval shrinks. -/
theorem damage (a b c : ℝ) (ha : |a - 459| ≤ 1/2)
    (hb : |b - 349| ≤ 1/2) (hc : |c - 248| ≤ 1/2) :
    0 < c / b ∧ c / b < 0.72 ∧ b / a < 0.77 ∧ c / a < 0.55 := by
  rw [abs_le] at ha hb hc
  have pa : 0 < a := by linarith
  have pb : 0 < b := by linarith
  have pc : 0 < c := by linarith
  rw [div_lt_iff₀ pb, div_lt_iff₀ pa, div_lt_iff₀ pa]
  exact ⟨div_pos pc pb, by linarith, by linarith, by linarith⟩

#print axioms damage

/-- A nonnegative weighted sum of squared displacement errors inherits
a common componentwise contraction. -/
theorem contraction {x y X Y a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (dx : x ≤ q * X) (dy : y ≤ q * Y) :
    a * x ^ 2 + b * y ^ 2 ≤ q ^ 2 * (a * X ^ 2 + b * Y ^ 2) := by
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx dx 2) ha,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy dy 2) hb]

-- claim: P7-result-7@1
/-- Table 3 at 20 μs and 4 MPa. Use units of 10⁻¹⁰ for both components
and the common grid with 12 spacings per horizon as reference. Weighted
squared errors contract by factors at most 0.8² and 0.64² along m = 2,
3, 6. Taking one weight zero also tests each direction separately.
No interpolation or numerical dynamics are run. -/
theorem displacement (x₂ x₃ x₆ y₂ y₃ y₆ a b : ℝ)
    (h₂ : |x₂ - 1620| ≤ 5) (h₃ : |x₃ - 873| ≤ 1/2) (h₆ : |x₆ - 136| ≤ 1/2)
    (v₂ : |y₂ - 4430| ≤ 5) (v₃ : |y₃ - 3500| ≤ 5) (v₆ : |y₆ - 2210| ≤ 5)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * x₃ ^ 2 + b * y₃ ^ 2 ≤ 0.8 ^ 2 * (a * x₂ ^ 2 + b * y₂ ^ 2) ∧
    a * x₆ ^ 2 + b * y₆ ^ 2 ≤ 0.64 ^ 2 * (a * x₃ ^ 2 + b * y₃ ^ 2) := by
  rw [abs_le] at h₂ h₃ h₆ v₂ v₃ v₆
  constructor <;> apply contraction ha hb <;> linarith

#print axioms displacement

end NonLocalLib.Application.P7Tables
