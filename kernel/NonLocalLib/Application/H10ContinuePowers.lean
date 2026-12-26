module

public import NonLocalLib.Kernel.CaputoCell
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H10 · Fractional derivative of the terms in the Mittag–Leffler series

The beta integral identifies each Caputo derivative in Lemma 2.3 of
Liao, McLean and Zhang, arXiv:1803.09879v3, p. 9. The derivative can
have a singularity at zero. All cell inequalities below are imposed
on open intervals and use integrable functions up to the endpoints.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H10Continue
open MeasureTheory Set Real NonLocalLib.Kernel.CaputoCell

variable {α β δ t a b c : ℝ}

/-- The normalized power of exponent β, including β = 0. -/
def power (β t : ℝ) := t ^ β / Gamma (β + 1)

/-- The derivative on positive times. -/
def density (β t : ℝ) := t ^ (β-1) / Gamma β

theorem power_nonneg (hβ : 0 ≤ β) (ht : 0 ≤ t) : 0 ≤ power β t :=
  div_nonneg (rpow_nonneg ht _) (Gamma_pos_of_pos (by linarith)).le

theorem power_mono (hβ : 0 ≤ β) (ha : 0 ≤ a) (hab : a ≤ b) :
    power β a ≤ power β b :=
  div_le_div_of_nonneg_right (rpow_le_rpow ha hab hβ) (Gamma_pos_of_pos (by linarith)).le

theorem power_zero (hβ : 0 < β) : power β 0 = 0 := by
  rw [power, zero_rpow hβ.ne', zero_div]

theorem density_nonneg (hβ : 0 < β) (ht : 0 ≤ t) : 0 ≤ density β t :=
  div_nonneg (rpow_nonneg ht _) (Gamma_pos_of_pos hβ).le

theorem density_integrable (hβ : 0 < β) :
    IntervalIntegrable (density β) volume a b := by
  exact (intervalIntegral.intervalIntegrable_rpow' (show -1 < β-1 by linarith)).div_const _

theorem density_integral (hβ : 0 < β) :
    (∫ s in a..b, density β s) = power β b - power β a := by
  unfold density power
  rw [intervalIntegral.integral_div, integral_rpow (Or.inl (show -1 < β-1 by linarith)),
    sub_add_cancel, Gamma_add_one hβ.ne', ← sub_div]
  ring

theorem density_deriv (hβ : 0 < β) (ht : 0 < t) :
    HasDerivAt (power β) (density β t) t := by
  have h := (hasDerivAt_rpow_const (x := t) (p := β) (Or.inl ht.ne')).div_const
    (Gamma (β+1))
  have key : density β t = β * t ^ (β-1) / Gamma (β+1) := by
    rw [density, Gamma_add_one hβ.ne']
    field_simp
  rw [key]
  exact h

/-- Real specialization of Euler's beta integral. -/
theorem beta_integral (hβ : 0 < β) (hδ : 0 < δ) :
    (∫ s : ℝ in (0:ℝ)..1, s ^ (β-1) * (1-s) ^ (δ-1)) =
      Gamma β * Gamma δ / Gamma (β+δ) := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal, Complex.ofReal_div, Complex.ofReal_mul,
    ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal,
    Complex.ofReal_add, ← Complex.betaIntegral_eq_Gamma_mul_div _ _ hβ hδ]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
  simp only [Complex.ofReal_mul, Complex.ofReal_cpow hx.1,
    Complex.ofReal_cpow (sub_nonneg.mpr hx.2), Complex.ofReal_sub, Complex.ofReal_one]

/-- The identity holds for every positive exponent β and t > 0. -/
theorem caputo_power (hα : α < 1) (hβ : 0 < β) (ht : 0 < t) :
    caputo α t (density β) = power (β-α) t := by
  have hγ := sub_pos.mpr hα
  have hscale := intervalIntegral.integral_comp_mul_left
    (a := 0) (b := 1) (fun s => kernel α t s * density β s) ht.ne'
  rw [mul_zero, mul_one, smul_eq_mul] at hscale
  have e : (∫ x in (0:ℝ)..1, kernel α t (t*x) * density β (t*x)) =
      ∫ x in (0:ℝ)..1, (t ^ (-α) * t ^ (β-1) / Gamma β) *
        (x ^ (β-1) * (1-x) ^ (1-α-1)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
    change kernel α t (t*x) * density β (t*x) =
      (t ^ (-α) * t ^ (β-1) / Gamma β) * (x ^ (β-1) * (1-x) ^ (1-α-1))
    rw [kernel, density, show t-t*x = t*(1-x) by ring, mul_rpow ht.le (sub_nonneg.mpr hx.2),
      mul_rpow ht.le hx.1, show (1:ℝ)-α-1 = -α by ring]
    ring
  rw [intervalIntegral.integral_const_mul, beta_integral hβ hγ] at e
  have he : t * (t ^ (-α) * t ^ (β-1)) = t ^ (β-α) := by
    rw [← rpow_add ht, show β-α = 1+(-α+(β-1)) by ring, rpow_add ht (1:ℝ), rpow_one]
  have hp := Gamma_pos_of_pos hβ
  have hq := Gamma_pos_of_pos hγ
  unfold caputo power
  rw [← mul_inv_cancel_left₀ ht.ne' (∫ s in (0:ℝ)..t, kernel α t s * density β s),
    ← hscale, e, show β+(1-α) = β-α+1 by ring, ← he]
  field_simp

theorem cell_integrable (hα : α < 1) (hβ : 0 < β) (ht : 0 < t)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t) :
    IntervalIntegrable (fun s => kernel α t s * density β s) volume a b := by
  have h := caputo_power hα hβ ht
  have hpos : 0 < power (β-α) t :=
    div_pos (rpow_pos_of_pos ht _) (Gamma_pos_of_pos (by linarith))
  rw [← h, caputo] at hpos
  have hi := intervalIntegral.intervalIntegrable_of_integral_ne_zero
    (show (∫ s in (0:ℝ)..t, kernel α t s * density β s) ≠ 0 by
      intro hzero
      rw [hzero, zero_div] at hpos
      exact hpos.false)
  apply hi.mono_set
  rw [uIcc_of_le hab, uIcc_of_le ht.le]
  exact Icc_subset_Icc ha hb

end NonLocalLib.Application.H10Continue
