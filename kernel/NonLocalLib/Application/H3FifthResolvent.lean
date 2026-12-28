module

public import NonLocalLib.Application.H3FifthDamped

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · A positive averaged resolvent for arbitrary complex exponents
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


theorem damped_identity (hg : Integrable g positive) (hg' : Measurable g) (hd : Measurable d)
    (hp : ∀ x > 0, 0 ≤ d x) (hz : 0 ≤ z.re) (hh : 0 < h) :
    Integrable (response g d z h) positive ∧
      (∫ r in Ioi (0:ℝ), Complex.exp (-(h:ℂ)*r) * characteristic g d z r) =
      ∫ x in Ioi (0:ℝ), response g d z h x := by
  have hi := damped_integrable hg hg' hd hp hz hh
  have he : (fun x => ∫ r in Ioi (0:ℝ), damped g d z h r x) =ᵐ[positive] response g d z h := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact damped_space hh (hp x hx) hz
  refine ⟨hi.integral_prod_right.congr he,?_⟩
  simp_rw [← damped_frequency]
  exact (integral_integral_swap hi).trans (integral_congr_ae he)

def lower (g d : ℝ → ℝ) (z : ℂ) (h x : ℝ) := (response g d z h x).re

theorem damped_bound (hg : Integrable g positive) (hg' : Measurable g) (hd : Measurable d)
    (hp : ∀ x > 0, 0 ≤ d x) (hz : 0 ≤ z.re) (hh : 0 < h)
    (hφ : Integrable (characteristic g d z) positive) :
    Integrable (lower g d z h) positive ∧
    (∫ x in Ioi (0:ℝ), lower g d z h x) ≤
      ∫ r in Ioi (0:ℝ), ‖characteristic g d z r‖ := by
  obtain ⟨hi,he⟩ := damped_identity hg hg' hd hp hz hh
  refine ⟨hi.re,?_⟩
  have h₁ : (∫ x in Ioi (0:ℝ), lower g d z h x) =
      (∫ x in Ioi (0:ℝ), response g d z h x).re := integral_re hi
  rw [h₁,← he]
  apply (Complex.re_le_norm _).trans
  apply norm_integral_le_of_norm_le hφ.norm
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [norm_mul,Complex.norm_exp]
  simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero]
  exact mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hh.le) hr.le))

#print axioms damped_bound

end Orbit

end NonLocalLib.Application.H3Fifth
