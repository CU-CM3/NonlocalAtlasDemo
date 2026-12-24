module

public import NonLocalLib.Application.N12Weights
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N12 · analytical obstruction to matching the partial areas

At h = 1, use the geometry in Appendix A, Figures A.5 and A.6.
For the corner use triangle plus circular segment, with chord g/√2
and apothem √(r² − g²/8). Only the eight neighboring cells enter.
The missing central square gives a fixed discrepancy for α = 2.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N12.Areas
open Real Weights

def gap (r : ℝ) := √((2*r)^2-1) - 1
def axisArea (r : ℝ) :=
  (gap r-1)/4 + r^2*arcsin (1/(2*r))
def cornerArea (r : ℝ) :=
  gap r ^ 2 / 8 + r^2*arcsin (gap r / (2*√2*r)) -
    gap r / (4*√2) * √((2*r)^2-(gap r)^2/2)

variable {r : ℝ}

theorem clip_angle (hr : 1/2 ≤ r) :
    arcsin (gap r / (2*√2*r)) = π/4 - arcsin (1/(2*r)) := by
  have h : 0 < r := by linarith
  have h₁ : 0 ≤ 1/(2*r) := by positivity
  have h₂ : 1/(2*r) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have sq : 0 ≤ (2*r)^2 - 1 := by nlinarith [sq_nonneg (2*r-1)]
  have hcos : cos (arcsin (1/(2*r))) = √((2*r)^2-1)/(2*r) := by
    rw [cos_arcsin,show 1 - (1/(2*r))^2 = ((2*r)^2-1)/(2*r)^2 by field_simp,
      Real.sqrt_div sq,Real.sqrt_sq (by positivity : 0 ≤ 2*r)]
  have hsin : sin (π/4 - arcsin (1/(2*r))) = gap r/(2*√2*r) := by
    rw [sin_sub,sin_pi_div_four,cos_pi_div_four,sin_arcsin (by linarith) h₂,hcos]
    unfold gap
    field_simp
    ring_nf
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  rw [←hsin]
  exact arcsin_sin (by linarith [arcsin_le_pi_div_two (1/(2*r)),pi_pos])
    (by linarith [arcsin_nonneg.mpr h₁,pi_pos])

theorem radical (hr : 1/2 ≤ r) :
    √((2*r)^2-(gap r)^2/2) = (gap r+2)/√2 := by
  have sq : 0 ≤ (2*r)^2 - 1 := by nlinarith [sq_nonneg (2*r-1)]
  have y : 0 ≤ (gap r+2)/√2 := by
    apply div_nonneg _ (by positivity)
    unfold gap
    linarith [Real.sqrt_nonneg ((2*r)^2-1)]
  have e : (2*r)^2-(gap r)^2/2 = ((gap r+2)/√2)^2 := by
    rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    unfold gap
    linarith [Real.sq_sqrt sq]
  rw [e, Real.sqrt_sq y]

/-- The four axial and four diagonal cells omit exactly one
unit of area from the disk in the clipped regime. -/
theorem partition (hr : 1/2 ≤ r) :
    4*axisArea r + 4*cornerArea r + 1 = π*r^2 := by
  unfold axisArea cornerArea
  rw [radical hr,clip_angle hr]
  have p : gap r / (4*√2) * ((gap r+2)/√2) = gap r*(gap r+2)/8 := by
    field_simp
    ring_nf
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  rw [p]
  ring

/-- One of the four exponents in Figure 4, α = 2, with h = 1.
Over the entire stated interval the two clipped areas cannot
both be the analytical matching weights. Areas here are defined
from the two sector constructions in Appendix A. This argument makes
no assertion for α = 0, 1 or 3. -/
theorem mismatch (hr : 1/√2 < r) (_hr' : r ≤ 3/2) :
    ¬ (axisArea r = axial 2 r 1 ∧ cornerArea r = diagonal 2 r 1) := by
  have h₂ : √(2:ℝ) ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have h : 1/2 ≤ (1:ℝ)/√2 := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have e := partition (h.trans hr.le)
  obtain ⟨a,b⟩ := inverse_square r (show (0:ℝ) < 1 by norm_num)
  rintro ⟨f,g⟩
  rw [f,g,a,b] at e
  linarith

#print axioms mismatch
end NonLocalLib.Application.N12.Areas
