module

public import NonLocalLib.Application.H3FifthScalePair

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Integrability along a ray would imply a pairwise Laplace integral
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

open NonLocalLib.Kernel.InverseClock
open Orbit NonLocalLib.Kernel.RandomTime
variable {U : W → ℝ → ℝ}

theorem orbit_row (g : ℝ → ℝ) (ht : 0 < t) (hu : 0 < u) (β : ℝ) (z : ℂ) :
    (∫ r in Ioi (0:ℝ), ‖orbitTime g β z u r‖) =
      exp (-1*u)*u^(-β)*(t^β*(∫ r in Ioi (0:ℝ), ‖characteristic g (clock t β) z r‖)) := by
  have he := integral_comp_mul_left_Ioi
    (fun r => ‖characteristic g (clock t β) z r‖) 0 (Real.rpow_pos_of_pos (div_pos hu ht) β)
  rw [mul_zero,smul_eq_mul] at he
  simp_rw [orbitTime,norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,
    orbit_scaling g ht hu β z]
  rw [integral_const_mul,he,Real.div_rpow hu.le ht.le,inv_div,Real.rpow_neg hu.le,div_eq_mul_inv]
  ring

theorem Stable.orbit_pair (hg : Stable g β κ) (ht : 0 < t)
    (hi : Integrable (characteristic g (clock t β) z) ray) :
    Integrable (Function.uncurry (orbitTime g β z)) (ray.prod ray) := by
  apply (integrable_prod_iff (measured_pair hg.measurable β z).aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have he := integrableOn_Ioi_comp_mul_left_iff (characteristic g (clock t β) z) 0
      (Real.rpow_pos_of_pos (div_pos hu ht) β)
    rw [mul_zero] at he
    have hh := (he.mpr hi).const_mul (exp (-1*u):ℂ)
    simp only [Function.uncurry_apply_pair,orbitTime,orbit_scaling g ht hu β z]
    exact hh
  let C := t^β*(∫ r in Ioi (0:ℝ), ‖characteristic g (clock t β) z r‖)
  apply ((origin_integrable hg.below one_pos).mul_const (Real.Gamma (1-β)*C)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  simp only [Function.uncurry_apply_pair,orbit_row g ht hu β z,origin,C]
  have hn := (Real.Gamma_pos_of_pos (sub_pos.mpr hg.below)).ne'
  field_simp

#print axioms Stable.orbit_pair

end Kinetic

end NonLocalLib.Application.H3Fifth
