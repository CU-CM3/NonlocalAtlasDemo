module

public import NonLocalLib.Application.H3
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Damping the characteristic integral without dropping its phase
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


abbrev positive := (volume : Measure ℝ).restrict (Ioi 0)

def characteristic (g d : ℝ → ℝ) (z : ℂ) (r : ℝ) :=
  ∫ x in Ioi (0:ℝ), Complex.exp (-((d x : ℂ) * z) * r) * (g x : ℂ)

def factor (h d : ℝ) (z : ℂ) := (h : ℂ) + (d : ℂ)*z

def damped (g d : ℝ → ℝ) (z : ℂ) (h r x : ℝ) :=
  Complex.exp (-factor h (d x) z * r) * (g x : ℂ)

def response (g d : ℝ → ℝ) (z : ℂ) (h x : ℝ) :=
  (factor h (d x) z)⁻¹ * (g x : ℂ)

theorem damped_norm (h : ℝ) (hr : 0 < r) (hd : 0 ≤ a) (hz : 0 ≤ z.re) :
    ‖Complex.exp (-factor h a z * r)‖ ≤ exp (-h*r) := by
  rw [Complex.norm_exp,exp_le_exp]
  simp only [factor,Complex.mul_re,Complex.neg_re,Complex.add_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,mul_zero,sub_zero]
  exact mul_le_mul_of_nonneg_right (neg_le_neg (le_add_of_nonneg_right (mul_nonneg hd hz))) hr.le

theorem damped_integrable (hg : Integrable g positive) (hg' : Measurable g) (hd : Measurable d)
    (hp : ∀ x > 0, 0 ≤ d x) (hz : 0 ≤ z.re) (hh : 0 < h) :
    Integrable (Function.uncurry (damped g d z h)) (positive.prod positive) := by
  have hi : Integrable (fun r => exp (-h*r)) positive := integrableOn_exp_mul_Ioi (by linarith) _
  have hm : Measurable (fun p : ℝ × ℝ => (g p.2 : ℂ)) := by fun_prop
  have hf : Measurable (fun p : ℝ × ℝ => Complex.exp (-factor h (d p.2) z * p.1)) := by
    unfold factor
    fun_prop
  refine (hi.mul_prod hg.norm).mono' (hf.aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_
  have ha : ∀ᵐ p ∂positive.prod positive, p ∈ Ioi 0 ×ˢ Ioi 0 := by
    unfold positive
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
  filter_upwards [ha] with p hp'
  change ‖Complex.exp (-factor h (d p.2) z * p.1) * (g p.2 : ℂ)‖ ≤ exp (-h*p.1)*‖g p.2‖
  rw [norm_mul,Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (damped_norm h hp'.1 (hp _ hp'.2) hz) (norm_nonneg _)

theorem damped_frequency (g d : ℝ → ℝ) (z : ℂ) (h r : ℝ) :
    (∫ x in Ioi (0:ℝ), damped g d z h r x) =
    Complex.exp (-(h:ℂ)*r) * characteristic g d z r := by
  rw [characteristic,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  simp only [damped,factor,neg_add,add_mul,Complex.exp_add,mul_assoc]

theorem damped_space (hh : 0 < h) (hd : 0 ≤ d x) (hz : 0 ≤ z.re) :
    (∫ r in Ioi (0:ℝ), damped g d z h r x) = response g d z h x := by
  have he : (-factor h (d x) z).re < 0 := by
    simp only [factor,Complex.neg_re,Complex.mul_re,Complex.add_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    linarith [mul_nonneg hd hz]
  unfold damped response
  rw [integral_mul_const,integral_exp_mul_complex_Ioi he]
  simp

#print axioms damped_space

end Orbit

end NonLocalLib.Application.H3Fifth
