module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# L1 · What can be inferred from two rounded error tables

arXiv:2005.10076v1, Tables 2 and 3. Units are hundredths of a percentage
point. These are exact arithmetic models, with explicit rounding
hypotheses, independent of the training implementation.
-/

@[expose] public section

noncomputable section

namespace NonLocalLib.Application.L1Tables

/-- Relative reduction of the mean error, expressed in percent. -/
def reduction (a b : ℝ) := 100 * (1 - b / a)

-- claim: L1-result-6@1
/-- Table 2 at δ = 0.5. Allow each sum of ten displayed errors an
uncertainty of five last-place units, and the first row a half unit.
The reduction in the mean rounds to 94 percent and the first-row
reduction exceeds 96 percent. The ratio of sums need not equal the
mean of individual reductions. No fits or PDE solutions are recomputed. -/
theorem signed (a b x y : ℝ)
    (ha : |a - (315+339+339+367+454+517+613+688+681+597)| ≤ 5)
    (hb : |b - (9+13+13+12+15+24+42+20+19+129)| ≤ 5)
    (hx : |x - 315| ≤ 1/2) (hy : |y - 9| ≤ 1/2) :
    93.5 < reduction a b ∧ reduction a b < 94.5 ∧ 96 < reduction x y := by
  rw [abs_le] at ha hb hx hy
  have hp : 0 < a := by linarith
  have hq : 0 < x := by linarith
  have h1 : b / a < 0.065 := (div_lt_iff₀ hp).mpr (by linarith)
  have h2 : 0.055 < b / a := (lt_div_iff₀ hp).mpr (by linarith)
  have h3 : y / x < 0.04 := (div_lt_iff₀ hq).mpr (by linarith)
  unfold reduction
  exact ⟨by linarith, by linarith, by linarith⟩

#print axioms signed

-- claim: L1-result-7@1
/-- Table 3 at δ = 1, s = 0.75. Assuming nearest-digit rounding, the
degree-five error is strictly smaller than each other reported learned
error and the reduction relative to truncation exceeds 96 percent.
Only the tabulated degrees are compared. No fractional solve is run. -/
theorem degreeFive (e₀ e₅ e₁₀ e₂₀ trunc : ℝ)
    (h₀ : |e₀ - 397| ≤ 1/2) (h₅ : |e₅ - 176| ≤ 1/2)
    (h₁₀ : |e₁₀ - 237| ≤ 1/2) (h₂₀ : |e₂₀ - 288| ≤ 1/2)
    (ht : |trunc - 4800| ≤ 50) :
    e₅ < e₀ ∧ e₅ < e₁₀ ∧ e₅ < e₂₀ ∧ 96 < reduction trunc e₅ := by
  rw [abs_le] at h₀ h₅ h₁₀ h₂₀ ht
  have h : e₅ / trunc < 0.04 := (div_lt_iff₀ (by linarith : 0 < trunc)).mpr (by linarith)
  unfold reduction
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

#print axioms degreeFive

end NonLocalLib.Application.L1Tables
