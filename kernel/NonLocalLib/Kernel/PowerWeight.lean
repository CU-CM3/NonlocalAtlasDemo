module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A₂ comparison for power weights on the positive half-line

The interval may meet zero. The factor is exact there and does not
depend on the position, length or aspect ratio of a mesh cell.
-/
@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.PowerWeight

def mass (a b α : ℝ) := ∫ y in a..b, y ^ α

variable {a b α : ℝ}

theorem mass_nonneg (ha : 0 ≤ a) (hab : a ≤ b) (p : ℝ) : 0 ≤ mass a b p :=
  intervalIntegral.integral_nonneg hab fun _ hx => Real.rpow_nonneg (ha.trans hx.1) _

lemma product {α : ℝ} (hl : -1 < α) (hr : α < 1) {x : ℝ} (hx : 0 ≤ x) :
    x ^ (α + 1) * x ^ (-α + 1) = x ^ 2 := by
  rw [← Real.rpow_add_of_nonneg hx (by linarith) (by linarith),
    show α + 1 + (-α + 1) = (2 : ℝ) by ring, Real.rpow_two]

theorem dual (hl : -1 < α) (hr : α < 1) (ha : 0 ≤ a) (hab : a ≤ b) :
    mass a b α * mass a b (-α) ≤ (b - a) ^ 2 / (1 - α ^ 2) := by
  have hb := ha.trans hab
  have hc := mul_pos (show 0 < α + 1 by linarith) (show 0 < -α + 1 by linarith)
  let x := b ^ (α + 1) * a ^ (-α + 1)
  let y := a ^ (α + 1) * b ^ (-α + 1)
  have hxy : x * y = (a * b) ^ 2 := by
    unfold x y
    rw [mul_pow, ← product hl hr ha, ← product hl hr hb]
    ring
  have cross : 2 * (a * b) ≤ x + y := by
    have hp : 0 ≤ x + y := by unfold x y; positivity
    apply le_of_sq_le_sq _ hp
    nlinarith only [hxy, sq_nonneg (x - y)]
  unfold mass
  rw [integral_rpow (Or.inl hl), integral_rpow (Or.inl (by linarith)),
    div_mul_div_comm, show 1 - α ^ 2 = (α + 1) * (-α + 1) by ring]
  apply div_le_div_of_nonneg_right _ hc.le
  unfold x y at cross
  nlinarith only [cross, product hl hr ha, product hl hr hb]

theorem endpoint (hl : -1 < α) (hr : α < 1) (hb : 0 ≤ b) :
    mass 0 b α * mass 0 b (-α) = b ^ 2 / (1 - α ^ 2) := by
  unfold mass
  rw [integral_rpow (Or.inl hl), integral_rpow (Or.inl (by linarith)),
    Real.zero_rpow (show α + 1 ≠ 0 by linarith),
    Real.zero_rpow (show -α + 1 ≠ 0 by linarith), sub_zero, sub_zero,
    div_mul_div_comm, product hl hr hb]
  ring

theorem geometricMean (hl : -1 < α) (hr : α < 1) (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.sqrt (mass a b α) * Real.sqrt (mass a b (-α)) ≤
      (b - a) / Real.sqrt (1 - α ^ 2) := by
  rw [← Real.sqrt_mul (mass_nonneg ha hab α)]
  have h := Real.sqrt_le_sqrt (dual hl hr ha hab)
  rwa [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (sub_nonneg.mpr hab)] at h

end NonLocalLib.Kernel.PowerWeight
