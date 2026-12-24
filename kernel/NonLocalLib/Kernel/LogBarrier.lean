module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logarithmic energy of a subsolution

The kernel ratio multiplies an exact sum of a squared increment and
a product of the endpoint values. This gives absorption without a
second choice of Young parameter. A factor of four in the logarithmic
comparison suffices for a uniform integral bound.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace NonLocalLib.Kernel.LogBarrier

private theorem one_side (x y : ℝ) (hy : 0 < y) (le : y ≤ x) :
    (Real.log x - Real.log y) ^ 2 ≤ 4 * ((x - y) ^ 2 / (x * y)) := by
  have hx := hy.trans_le le
  have ratio : 1 ≤ x / y := (one_le_div hy).mpr le
  have sq : 1 ≤ Real.sqrt (x / y) := Real.one_le_sqrt.mpr ratio
  have comp := Real.log_le_sub_one_of_pos
    (Real.sqrt_pos_of_pos (div_pos hx hy))
  rw [Real.log_sqrt (div_pos hx hy).le, Real.log_div hx.ne' hy.ne'] at comp
  have low := sub_nonneg.mpr (Real.log_le_log hy le)
  have sqr := pow_le_pow_left₀ low
    (show Real.log x - Real.log y ≤ 2 * (Real.sqrt (x / y) - 1) by linarith only [comp]) 2
  refine sqr.trans ?_
  rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have eq : (x - y) ^ 2 / (x * y) =
      ((Real.sqrt (x / y)) ^ 2 - 1) ^ 2 / Real.sqrt (x / y) ^ 2 := by
    rw [Real.sq_sqrt (div_pos hx hy).le]
    field_simp
  rw [eq, le_div_iff₀ (sq_pos_of_pos (by linarith only [sq]))]
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (by linarith only [sq]) (by linarith only [sq]))
    (by linarith only [sq]) 2

def ratio (x y : ℝ) := (x - y) ^ 2 / ((1 - x) * (1 - y))

def dual (x y : ℝ) :=
  (x * (1 - y) + y * (1 - x)) ^ 2 / ((1 - x) * (1 - y))

theorem dual_eq {x y : ℝ} (hx : x < 1) (hy : y < 1) :
    dual x y = ratio x y + 4 * x * y := by
  have ha := sub_pos.mpr hx
  have hb := sub_pos.mpr hy
  unfold dual ratio
  field_simp
  ring

theorem log_le {x y : ℝ} (hx : x < 1) (hy : y < 1) :
    (Real.log (1 - x) - Real.log (1 - y)) ^ 2 ≤ 4 * ratio x y := by
  unfold ratio
  rcases le_total x y with h | h
  · have cmp := one_side (1 - x) (1 - y) (sub_pos.mpr hy) (by linarith only [h])
    rw [show (1 - x - (1 - y)) ^ 2 = (x - y) ^ 2 by ring] at cmp
    exact cmp
  · have cmp := one_side (1 - y) (1 - x) (sub_pos.mpr hx) (by linarith only [h])
    rw [show (1 - y - (1 - x)) ^ 2 = (x - y) ^ 2 by ring, mul_comm (1 - y),
      show (Real.log (1 - y) - Real.log (1 - x)) ^ 2 =
        (Real.log (1 - x) - Real.log (1 - y)) ^ 2 by ring] at cmp
    exact cmp

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {V : X → ℝ} {S R : X × X → ℝ} {c M : ℝ}

def diff (S : X × X → ℝ) (v : X → ℝ) (q : X × X) :=
  S q * ratio (v q.1) (v q.2)

def rhs (R : X × X → ℝ) (v : X → ℝ) (q : X × X) :=
  R q * dual (v q.1) (v q.2)

def prod (R : X × X → ℝ) (v : X → ℝ) (q : X × X) :=
  R q * v q.1 * v q.2

def logSquare (S : X × X → ℝ) (v : X → ℝ) (q : X × X) :=
  S q * (Real.log (1 - v q.1) - Real.log (1 - v q.2)) ^ 2

/-- Absorb the weighted increment on the right of the test inequality,
then compare with the energy of the logarithm. -/
theorem absorb (vc : ∀ x, V x < 1)
    (pos : ∀ q, 0 ≤ S q) (anti : ∀ q, R q ≤ c * S q) (hc : c < 1)
    (fi : Integrable (diff S V) (μ.prod μ)) (fr : Integrable (rhs R V) (μ.prod μ))
    (fp : Integrable (prod R V) (μ.prod μ)) (fl : Integrable (logSquare S V) (μ.prod μ))
    (bound : (∫ q, prod R V q ∂μ.prod μ) ≤ M)
    (test : (∫ q, diff S V q ∂μ.prod μ) ≤ ∫ q, rhs R V q ∂μ.prod μ) :
    (∫ q, logSquare S V q ∂μ.prod μ) ≤ 16 * M / (1 - c) := by
  have right (q : X × X) : rhs R V q ≤ c * diff S V q + 4 * prod R V q := by
    unfold rhs diff prod
    rw [dual_eq (vc _) (vc _)]
    have h : 0 ≤ ratio (V q.1) (V q.2) :=
      div_nonneg (sq_nonneg _) (mul_nonneg (sub_pos.mpr (vc _)).le (sub_pos.mpr (vc _)).le)
    linarith only [mul_le_mul_of_nonneg_right (anti q) h]
  have upper := test.trans (integral_mono fr
    ((fi.const_mul c).add (fp.const_mul 4)) right)
  simp only [Pi.add_apply] at upper
  rw [integral_add (fi.const_mul c) (fp.const_mul 4), integral_const_mul,
    integral_const_mul] at upper
  have low (q : X × X) : logSquare S V q ≤ 4 * diff S V q := by
    unfold logSquare diff
    rw [mul_left_comm 4]
    exact mul_le_mul_of_nonneg_left (log_le (vc _) (vc _)) (pos q)
  have cmp := integral_mono fl (fi.const_mul 4) low
  rw [integral_const_mul] at cmp
  rw [le_div_iff₀ (sub_pos.mpr hc)]
  linarith only [mul_le_mul_of_nonneg_right cmp (sub_pos.mpr hc).le, upper, bound]

end NonLocalLib.Kernel.LogBarrier
