module

public import NonLocalLib.Application.H3FifthProcessFourier

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Linking the orbit parameter to physical time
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

theorem Stable.amplitude_orbit (hg : Stable g β κ) (ht : 0 < t) (r : ℝ) (z : ℂ) :
    amplitude g β ((r:ℂ)*z) t = characteristic g (clock t β) z r := by
  rw [hg.amplitude_mixture ht,characteristic]
  apply integral_congr_ae
  filter_upwards with x
  congr 2
  ring

theorem orbit_scaling (g : ℝ → ℝ) (ht : 0 < t) (hu : 0 < u) (β : ℝ) (z : ℂ) (r : ℝ) :
    characteristic g (clock u β) z r =
      characteristic g (clock t β) z ((u/t)^β*r) := by
  unfold characteristic
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have he : clock u β x = (u/t)^β * clock t β x := by
    rw [clock,clock,← Real.mul_rpow (div_pos hu ht).le (div_pos ht hx).le,
      div_mul_div_cancel₀ ht.ne']
  dsimp only
  rw [he,Complex.ofReal_mul,Complex.ofReal_mul]
  congr 2
  ring

def orbitTime (g : ℝ → ℝ) (β : ℝ) (z : ℂ) (u r : ℝ) :=
  (exp (-1*u):ℂ)*characteristic g (clock u β) z r

theorem measured_pair (hg : Measurable g) (β : ℝ) (z : ℂ) :
    Measurable (Function.uncurry (orbitTime g β z)) := by
  have hf : Measurable (fun a : (ℝ × ℝ) × ℝ =>
      Complex.exp (-((clock a.1.1 β a.2:ℂ)*z)*a.1.2)*(g a.2:ℂ)) := by
    unfold clock
    fun_prop
  have hu : Measurable (fun a : ℝ × ℝ => (exp (-1*a.1):ℂ)) := by fun_prop
  exact hu.mul (hf.stronglyMeasurable.integral_prod_right' (ν := ray)).measurable

#print axioms orbit_scaling

end Kinetic

end NonLocalLib.Application.H3Fifth
