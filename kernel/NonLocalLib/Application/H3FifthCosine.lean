module

public import NonLocalLib.Application.H3FifthResolvent

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · A lower bound after averaging over the scaling parameter
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
open Real
namespace Orbit
variable {z : ℂ} {g d : ℝ → ℝ} {a b h L R p : ℝ}


def phase (z : ℂ) := (1+z.re)^2 + z.im^2

theorem phase_pos (hz : 0 < z.re) : 0 < phase z := by
  unfold phase
  positivity

theorem lower_eq (g d : ℝ → ℝ) (z : ℂ) (h x : ℝ) :
    lower g d z h x = (h+d x*z.re) / ((h+d x*z.re)^2+(d x*z.im)^2) * g x := by
  simp [lower,response,Complex.mul_re,Complex.inv_re,Complex.normSq_apply,factor,
    Complex.mul_im,pow_two]

theorem lower_nonneg (hz : 0 < z.re) (hg : 0 ≤ g x) (hh : 0 < h) (hd : 0 ≤ d x) :
    0 ≤ lower g d z h x := by
  rw [lower_eq]
  positivity

theorem lower_bound (hz : 0 < z.re) (hg : 0 ≤ g x) (hh : 0 < h) (hd : h ≤ d x) :
    (z.re / phase z) * (g x / d x) ≤ lower g d z h x := by
  have hp := hh.trans_le hd
  have h₁ : 0 < (h+d x*z.re)^2+(d x*z.im)^2 := by positivity
  have h₂ : (h+d x*z.re)^2+(d x*z.im)^2 ≤ (d x)^2 * phase z := by
    have ht : h+d x*z.re ≤ d x*(1+z.re) := by linarith
    calc
      _ ≤ (d x*(1+z.re))^2+(d x*z.im)^2 :=
        add_le_add (pow_le_pow_left₀ (by positivity) ht 2) le_rfl
      _ = _ := by unfold phase; ring
  have hc := phase_pos hz
  rw [lower_eq]
  calc
    _ = (d x*z.re)/((d x)^2 * phase z) * g x := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div₀
      (by positivity) (by linarith : d x*z.re ≤ h+d x*z.re) h₁ h₂) hg

def clock (t β x : ℝ) := (t/x)^β

theorem clock_pos (ht : 0 < t) (hx : 0 < x) (β : ℝ) : 0 < clock t β x :=
  Real.rpow_pos_of_pos (div_pos ht hx) β

theorem clock_anti (ht : 0 < t) (hβ : 0 < β) (hx : 0 < x) (hr : x ≤ R) :
    clock t β R ≤ clock t β x :=
  Real.rpow_le_rpow (div_nonneg ht.le (hx.trans_le hr).le)
    (div_le_div_of_nonneg_left ht.le hx hr) hβ.le

/-- The positive constant in the logarithmic divergence estimate. -/
def gain (z : ℂ) (a t β : ℝ) := z.re / phase z * (a/t^β)

theorem gain_pos (hz : 0 < z.re) (ha : 0 < a) (ht : 0 < t) (β : ℝ) :
    0 < gain z a t β :=
  mul_pos (div_pos hz (phase_pos hz)) (div_pos ha (Real.rpow_pos_of_pos ht _))

theorem inverse_tail (hz : 0 < z.re) (ha : 0 < a) (ht : 0 < t) (hβ : 0 < β)
    (hx : 0 < x) (hr : x ≤ R) (hg : a*x^(-β-1) ≤ g x) :
    gain z a t β * x⁻¹ ≤ lower g (clock t β) z (clock t β R) x := by
  have hpos := clock_pos ht hx β
  have hgn : 0 ≤ g x := le_trans (by positivity) hg
  have h₁ : a*x^(-β-1) / clock t β x = (a/t^β)*x⁻¹ := by
    rw [clock,Real.div_rpow ht.le hx.le,Real.rpow_sub_one hx.ne',
      Real.rpow_neg hx.le]
    have := Real.rpow_pos_of_pos hx β
    have := Real.rpow_pos_of_pos ht β
    field_simp
  refine le_trans ?_ (lower_bound hz hgn (clock_pos ht (hx.trans_le hr) β)
    (clock_anti ht hβ hx hr))
  rw [gain,mul_assoc,← h₁]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hg hpos.le)
    (div_pos hz (phase_pos hz)).le

#print axioms inverse_tail

end Orbit

end NonLocalLib.Application.H3Fifth
