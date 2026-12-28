module

public import NonLocalLib.Application.H3ClockTransform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · The real power law for the clock

Pass through the continuous multiplicative law, then take the modulus to identify the real power without choosing a complex logarithm.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Clock

open MeasureTheory Set Filter Topology
open scoped ENNReal
open ProbabilityTheory Real
open NonLocalLib.Kernel InverseClock
open NonLocalLib.Application.H3Fifth IndependentLimits PositiveTransform

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → ℝ → ℝ} {β : ℝ}

namespace Law
variable (c : Law P U β)
include c

theorem laplace (h : Separated Unit P U) {t : ℝ} (ht : 0 < t) :
    trans P (fun ω => U ω 1) (t^(1/β)) = (trans P (fun ω => U ω 1) 1)^t := by
  let R := fun t : ℝ => trans P (fun ω => U ω 1) ((max t 0)^(1/β))
  have hv : 0 < 1/β := zero_lt_one.trans c.exponent
  have hi : R 0 = 1 := by
    simp only [R,max_self,Real.zero_rpow hv.ne']
    have hz (x : ℝ) : test 0 x = 1 := by
      change exp (-(max 0 0)*(max x 0)) = 1
      simp
    simp [PositiveTransform.trans,hz]
  have hM : Kinetic.MultiplicativeTime (fun t => (R t:ℂ)) := by
    refine ⟨Complex.continuous_ofReal.comp c.continuous_rate,by rw [hi,Complex.ofReal_one],?_⟩
    intro u hu v h'
    rcases hu.eq_or_lt with rfl|hu
    · simp [hi]
    rcases h'.eq_or_lt with rfl|h'
    · simp [hi]
    simp only [R,max_eq_left hu.le,max_eq_left h'.le,max_eq_left (add_pos hu h').le,
      c.product h hu h',Complex.ofReal_mul]
  obtain ⟨z,hz⟩ := hM.exponential
  have hx (y : ℝ) (hy : 0 < y) :
      trans P (fun ω => U ω 1) (y^(1/β)) = exp (-z.re*y) := by
    have hy' := congrArg norm (hz y hy)
    simpa only [R,max_eq_left hy.le,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (pos (P := P) (c.eval _ zero_le_one) _),Complex.norm_exp,
      Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] using hy'
  have ho := hx 1 one_pos
  rw [Real.one_rpow,mul_one] at ho
  rw [hx _ ht,ho,← Real.exp_mul]

#print axioms laplace

end Law

end NonLocalLib.Application.H3.Clock
