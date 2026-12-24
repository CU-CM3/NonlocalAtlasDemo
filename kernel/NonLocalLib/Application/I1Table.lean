module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# I1 · Arithmetic of the last mesh doublings

arXiv:1310.2558v2, Tables 1 and 2. Each pair of printed errors has
a common decimal scale, which cancels in the ratio. The checks below
use the displayed numbers as exact inputs. Unknown unrounded errors
can produce slightly different rates. No experiment is run here.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I1Table

def rate (a b : ℝ) := Real.log (a / b) / Real.log 2

/-- Certify an order interval without using a floating-point logarithm. -/
theorem certify {a b : ℝ} {p q : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hl : 2^p * b^200 < a^200) (hu : a^200 < 2^q * b^200) :
    (p : ℝ)/200 < rate a b ∧ rate a b < (q : ℝ)/200 := by
  have hp := Real.log_lt_log (by positivity) hl
  have hq := Real.log_lt_log (by positivity) hu
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hp hq
  norm_num only [Nat.cast_ofNat] at hp hq
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [rate, Real.log_div ha.ne' hb.ne', lt_div_iff₀ h₂, div_lt_iff₀ h₂]
  constructor <;> linarith only [hp, hq]

-- claim: I1-result-5@1
/-- Table 1 (A), final doubling. The orders computed from the
displayed L² and coefficient error columns lie strictly within the
rounding bins for 1.00 and 0.61. This checks arithmetic, not the
computed errors or a convergence theorem. -/
theorem dataA :
    (0.995 < rate 509 254 ∧ rate 509 254 < 1.005) ∧
    (0.605 < rate 248 162 ∧ rate 248 162 < 0.615) := by
  constructor
  · have h := certify (p := 199) (q := 201) (a := 509) (b := 254)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at h ⊢
    exact h
  · have h := certify (p := 121) (q := 123) (a := 248) (b := 162)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at h ⊢
    exact h
#print axioms dataA

-- claim: I1-result-6@1
/-- Table 2 (B) at radius 2⁻⁴, final doubling. The displayed errors
give orders in the rounding bins for 2.06 and 2.00. The table entries
are inputs, with no independent finite element simulation. -/
theorem dataB :
    (2.055 < rate 801 192 ∧ rate 801 192 < 2.065) ∧
    (1.995 < rate 759 190 ∧ rate 759 190 < 2.005) := by
  constructor
  · have h := certify (p := 411) (q := 413) (a := 801) (b := 192)
      (by norm_num) (by norm_num)
      (by rw [show (411 : ℕ) = 200+211 from rfl, pow_add]; norm_num)
      (by rw [show (413 : ℕ) = 200+213 from rfl, pow_add]; norm_num)
    norm_num at h ⊢
    exact h
  · have h := certify (p := 399) (q := 401) (a := 759) (b := 190)
      (by norm_num) (by norm_num)
      (by rw [show (399 : ℕ) = 200+199 from rfl, pow_add]; norm_num)
      (by rw [show (401 : ℕ) = 200+201 from rfl, pow_add]; norm_num)
    norm_num at h ⊢
    exact h
#print axioms dataB

end NonLocalLib.Application.I1Table
