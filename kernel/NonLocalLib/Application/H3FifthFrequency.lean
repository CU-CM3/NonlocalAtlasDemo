module

public import NonLocalLib.Application.H3FifthKernelTransform

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · The stable-clock transform against each complex spatial mode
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
namespace Kinetic
variable {g : ℝ → ℝ} {κ a y : ℝ} {z : ℂ}


def mode (g : ℝ → ℝ) (β s : ℝ) (z : ℂ) (t y : ℝ) :=
  ((exp (-s*t) * mixing g β y t : ℝ) : ℂ) * Complex.exp (-z*y)

def amplitude (g : ℝ → ℝ) (β : ℝ) (z : ℂ) (t : ℝ) :=
  ∫ y in Ioi (0:ℝ), (mixing g β y t : ℂ) * Complex.exp (-z*y)

theorem Stable.mode_vertical (h : Stable g β κ) (hs : 0 < s) (hy : 0 < y) (z : ℂ) :
    (∫ t in Ioi (0:ℝ), mode g β s z t y) =
      ((κ*s^(β-1):ℝ):ℂ)*Complex.exp (-(((κ*s^β:ℝ):ℂ)+z)*y) := by
  unfold mode
  rw [integral_mul_const,integral_complex_ofReal,(h.kernel_transform hs hy).2,
    Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_mul (-(κ*s^β)) y,Complex.ofReal_neg,
    neg_add,add_mul,Complex.exp_add,mul_assoc]

theorem Stable.mode_norm (h : Stable g β κ) (hs : 0 < s) (hy : 0 < y) (z : ℂ) :
    (∫ t in Ioi (0:ℝ), ‖mode g β s z t y‖) =
      κ*s^(β-1)*exp ((-(κ*s^β)-z.re)*y) := by
  have he : EqOn (fun t => ‖mode g β s z t y‖) (fun t =>
      (exp (-s*t)*mixing g β y t) * exp (-z.re*y)) (Ioi 0) := by
    intro t ht
    simp only [mode,norm_mul,Complex.norm_real,Real.norm_of_nonneg
      (mul_nonneg (exp_pos _).le (h.mixing_nonneg hy ht)),Complex.norm_exp,Complex.mul_re,
      Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi he,integral_mul_const,(h.kernel_transform hs hy).2,
    sub_eq_add_neg (-(κ*s^β)) z.re,add_mul,exp_add,mul_assoc]

theorem Stable.mode_integrable (h : Stable g β κ) (hs : 0 < s) (hz : 0 ≤ z.re) :
    Integrable (Function.uncurry (mode g β s z)) (ray.prod ray) := by
  have hg := h.measurable
  have hm : Measurable (Function.uncurry (mode g β s z)) := by
    unfold Function.uncurry mode mixing rootTime
    fun_prop
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hi : Integrable (fun t => ((exp (-s*t)*mixing g β y t : ℝ):ℂ)) ray :=
      (h.kernel_transform hs hy).1.ofReal
    exact hi.mul_const (Complex.exp (-z*y))
  have hm' := mul_pos h.scale (Real.rpow_pos_of_pos hs β)
  have hi := (integrableOn_exp_mul_Ioi (by linarith : -(κ*s^β)-z.re < 0) 0).const_mul
    (κ*s^(β-1))
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact (h.mode_norm hs hy z).symm

#print axioms Stable.mode_integrable

end Kinetic

end NonLocalLib.Application.H3Fifth
