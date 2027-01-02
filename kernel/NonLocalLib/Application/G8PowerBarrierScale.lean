module

public import NonLocalLib.Application.G8DebiasStatement
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · homogeneity of the error after clearing two radial powers
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.PowerBarrier

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

variable {d : ℕ} {o x y : Vec d} {r h β α p s : ℝ}

def scaled (d : ℕ) (K A F D C r s : ℝ) :=
  let u := 2*F*r+F/2*A
  let v := 2*D*r+F/2*A*s+(A+A*s)*(F+D)/2*(r*s)
  d*(2*F*C*r*K) + (d*(d*((2*F*C+2*u*C)*(K*r*s))))/2 +
    K*(2*F*C*s+u*C*s+v*C)

theorem balance (d : ℕ) (K A F D C : ℝ) (hr : 0 < r) (h : ℝ) :
    r^2 * Debias.error d K h 1 2 (A/r) (h*(A/r^2)) F D (C/r) (C/r^2) (C/r^3) =
      scaled d K A F D C r (h/r) := by
  unfold Debias.error Debias.estimate Debias.discrepancy Debias.residualCost
    Debias.productError Debias.firstBound scaled
  field_simp

def margin (d : ℕ) (α β p r : ℝ) := α - (1+(r/p)^α)*(d+β-2)

theorem margin_pos (ha : 0 ≤ α) (hb : β < α + 2 - d) (p : ℝ) : 0 < margin d α β p 0 := by
  unfold margin
  rcases ha.eq_or_lt with h|h
  · subst α
    rw [Real.rpow_zero]
    linarith
  · rw [zero_div,Real.zero_rpow h.ne']
    linarith

end NonLocalLib.Application.G8.PowerBarrier
