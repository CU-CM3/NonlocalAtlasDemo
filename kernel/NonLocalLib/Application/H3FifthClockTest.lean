module

public import NonLocalLib.Application.H3FifthClockLaw

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Substitution against arbitrary complex tests of the inverse clock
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

theorem Stable.substitution (h : Stable g β κ) (ht : 0 < t) (f : ℝ → ℂ) :
    (∫ x in Ioi (0:ℝ), (g x : ℂ)*f (clock t β x)) =
    ∫ y in Ioi (0:ℝ), (mixing g β y t : ℂ)*f y := by
  let J (y : ℝ) := -(t/(β*y*rootTime β y))
  have hd : ∀ y ∈ Ioi (0:ℝ), HasDerivWithinAt (inverseScale t β) (J y) (Ioi 0) y :=
    fun _ hy => (inverseScale_derivative h.exponent hy t).hasDerivWithinAt
  have hi : InjOn (inverseScale t β) (Ioi 0) := by
    intro x hx y hy he
    rw [← inverseScale_left ht h.exponent hx,he,inverseScale_left ht h.exponent hy]
  have hv := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hi
    (fun x => (g x : ℂ)*f (clock t β x))
  rw [inverseScale_image ht h.exponent] at hv
  refine hv.trans (setIntegral_congr_fun measurableSet_Ioi ?_)
  intro y hy
  have hj : 0 < t/(β*y*rootTime β y) := div_pos ht
    (mul_pos (mul_pos h.exponent hy) (scale_pos β hy))
  simp only [clock,inverseScale_left ht h.exponent hy]
  simp only [J,abs_neg,abs_of_pos hj]
  simp only [Complex.real_smul,inverseScale,mixing,Complex.ofReal_mul,mul_assoc]

theorem ClockLaw.test (c : ClockLaw Q U g β) (h : Stable g β κ) (ht : 0 < t)
    {f : ℝ → ℂ} (hm : Measurable f) :
    (∫ w, f (inverse (U w) t) ∂Q) =
    ∫ y in Ioi (0:ℝ), (mixing g β y t : ℂ)*f y := by
  have hv : Measurable (clock t β) := by unfold clock; fun_prop
  have hd := c.coordinates 1 one_pos.le
  rw [← integral_map (inverse_measurable c.paths c.coordinates t).aemeasurable
    hm.aestronglyMeasurable,c.inverse_distribution h.exponent ht]
  change (∫ r, f r ∂Q.map ((clock t β) ∘ (fun w => U w 1))) = _
  rw [← Measure.map_map hv hd,c.density,integral_map hv.aemeasurable hm.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul h.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),← h.substitution ht]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [ENNReal.toReal_ofReal (h.positive x hx),Complex.real_smul]

#print axioms ClockLaw.test

end Kinetic

end NonLocalLib.Application.H3Fifth
