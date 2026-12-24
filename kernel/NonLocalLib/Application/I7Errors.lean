module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# I7 · State energy errors and a numerical reference

arXiv:1810.04262v1, Section 5. The disk example has an analytic
solution. On the L-shaped domain the error is measured against a
refined numerical solution. These two models keep those cases separate.
-/

@[expose] public section

noncomputable section

namespace NonLocalLib.Application.I7Errors

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- claim: I7-result-6@1
/-- Exact control benchmark for the graded disk tests. For s > 0 and
upper bound 0 < b ≤ 1, clipping the radial profile at ±b reaches the
upper constraint exactly on the closed disk of radius √(1−b^(1/s)).
The input profile and the manufactured optimality system are separate. -/
theorem activeRadius {s b r : ℝ} (hs : 0 < s) (hb : 0 < b) (hb' : b ≤ 1)
    (hr : 0 ≤ r) (hr' : r ≤ 1) :
    max (-b) (min b ((1 - r ^ 2) ^ s)) = b ↔ r ≤ √(1 - b ^ (1/s)) := by
  have hr2 : 0 ≤ 1 - r ^ 2 := by nlinarith
  have ht := Real.rpow_le_rpow_of_exponent_ge hb hb' (show (0 : ℝ) ≤ 1/s by positivity)
  rw [Real.rpow_zero] at ht
  rw [max_eq_right (le_trans (neg_nonpos.mpr hb.le)
      (le_min hb.le (Real.rpow_nonneg hr2 s))), min_eq_left_iff,
    Real.le_sqrt hr (sub_nonneg.mpr ht)]
  have eq : (b ^ (1/s)) ^ s = b := by
    rw [← Real.rpow_mul hb.le, one_div, inv_mul_cancel₀ hs.ne', Real.rpow_one]
  have hiff := Real.rpow_le_rpow_iff (Real.rpow_nonneg hb.le (1/s)) hr2 hs
  rw [eq] at hiff
  rw [hiff]
  constructor <;> intro h <;> linarith

#print axioms activeRadius

-- claim: I7-result-6@1
/-- Energy-error model for the manufactured disk tests. Derive (73)
from the exact and discrete equations and symmetry. Only the discrete
solution itself needs to be an admissible discrete test. This gives
the state-error quantity used in the rate study, without verifying
the control errors or the empirical slopes on graded meshes. -/
theorem disk (A : E →L[ℝ] E →L[ℝ] ℝ) (f z zh : E → ℝ)
    (u uh : E) (symm : ∀ v w, A v w = A w v)
    (exactEq : ∀ v, A u v = f v + z v)
    (discreteEq : A uh uh = f uh + zh uh) :
    A (u - uh) (u - uh) = (f u + z u) - 2 * z uh - f uh + zh uh := by
  have expand : A (u - uh) (u - uh) = A u u - A uh u - (A u uh - A uh uh) := by
    simp
    ring
  rw [expand, symm uh u, exactEq, exactEq, discreteEq]
  ring

#print axioms disk

-- claim: I7-result-7@1
/-- Reference-solution model for Section 5.2. The size of the reference
error bounds the absolute bias in each measured norm. With aligned
leading errors at coarse, fine and reference resolutions, the ratio
of successive observed errors strictly exceeds the true ratio. The
alignment is an extra assumption and the measured plot is not rerun. -/
theorem bias (u ref : E) :
    (∀ x, |‖x - ref‖ - ‖x - u‖| ≤ ‖ref - u‖) ∧
    ∀ (x y d : E) (a b c : ℝ), 0 < c → c < b → b < a → d ≠ 0 →
      x = u + a • d → y = u + b • d → ref = u + c • d →
      ‖x - u‖ / ‖y - u‖ < ‖x - ref‖ / ‖y - ref‖ := by
  constructor
  · intro x
    have h := abs_norm_sub_norm_le (x - ref) (x - u)
    simpa only [sub_sub_sub_cancel_left, norm_sub_rev u ref] using h
  intro x y d a b c hc hcb hba hd hx hy href
  have hb := hc.trans hcb
  have ha := hb.trans hba
  have hnorm := norm_pos_iff.mpr hd
  rw [hx, hy, href, add_sub_cancel_left, add_sub_cancel_left, add_sub_add_left_eq_sub,
    add_sub_add_left_eq_sub, ← sub_smul, ← sub_smul]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos ha, abs_of_pos hb,
    abs_of_pos (sub_pos.mpr hcb), abs_of_pos (sub_pos.mpr (hcb.trans hba))]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_pos (mul_pos hc (sub_pos.mpr hba)) (sq_pos_of_pos hnorm)]

#print axioms bias

end NonLocalLib.Application.I7Errors
