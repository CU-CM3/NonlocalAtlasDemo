module

public import NonLocalLib.Kernel.ShearPrimitives
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Initial traces after space integration

The integral of the pointwise time derivative of the velocity vanishes
at time zero, whereas the derivative of the integral equals two. The
continuous extension of integrated kinetic energy takes the value 4/15
there, even though the actual kinetic energy vanishes initially.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.ConcentratingShear

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

private theorem ftc {t : ℝ} (ht : t ≠ 0) {F f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hd : ∀ z, 0 < z + t^2 → HasDerivAt F (f z) z) :
    (∫ z in (0:ℝ)..1, f z) = F 1 - F 0 := by
  rw [← uIcc_of_le zero_le_one] at hf
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z hz => hd z ?_)
    (hf.intervalIntegrable)
  rw [uIcc_of_le zero_le_one] at hz
  exact add_pos_of_nonneg_of_pos hz.1 (sq_pos_of_ne_zero ht)

theorem integral_speed (t : ℝ) :
    (∫ z in (0:ℝ)..1, speed t z) = meanSpeed t := by
  by_cases h : t = 0
  · simp [h,meanSpeed]
  rw [ftc h (continuous_slices t).2.1 (F := fun z => 2*t*(profile t z)^2)
    (fun _ hp => speed_primitive hp)]
  simp [meanSpeed,profile,div_eq_mul_inv]

theorem integral_energy {t : ℝ} (h : t ≠ 0) :
    (∫ z in (0:ℝ)..1, energy t z) = mass t := by
  rw [ftc h (continuous_quadratic t).1 (F := fun z => massPoly (profile t z))
    (fun _ hp => energy_primitive hp)]
  simp [mass,profile,massPoly]

theorem integral_power (t : ℝ) :
    (∫ z in (0:ℝ)..1, power t z) = rate t := by
  by_cases h : t = 0
  · simp [h,power,rate]
  rw [ftc h (continuous_quadratic t).2 (F := fun z => -16*z^3*t^5/(z+t^2)^6)
    (fun _ hp => power_primitive hp)]
  simp [rate]

theorem work (t : ℝ) : (∫ s in (0:ℝ)..t, rate s) = mass t - 4/15 := by
  have hc : Continuous rate := by
    unfold rate
    exact Continuous.div (by fun_prop) (by fun_prop) (by intro s; positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => mass_deriv s)
    (hc.intervalIntegrable _ _), mass_initial]

end NonLocalLib.Kernel.ConcentratingShear
