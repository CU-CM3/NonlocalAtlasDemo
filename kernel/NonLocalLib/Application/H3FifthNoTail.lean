module

public import NonLocalLib.Application.H3FifthSteady

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Averaging in physical time keeps the whole complex phase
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

theorem Stable.orbit_column (h : Stable g β κ) (hz : 0 ≤ z.re) (hr : 0 < r) :
    (∫ u in Ioi (0:ℝ), orbitTime g β z u r) = steady κ z r := by
  have hp : 0 ≤ ((r:ℂ)*z).re := by
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_nonneg hr.le hz
  have he := h.amplitude_laplace one_pos hp
  simp only [Real.one_rpow,mul_one] at he
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [orbitTime,h.amplitude_orbit hu]

-- claim: H3-t4-3@1
/-- Journal p. 634, alternate argument for (4.9). No pointwise tail
asymptotic is needed. Integrability on a scaling orbit at a fixed
positive time would imply it for the Laplace average at parameter one,
which equals κ/(κ+r z) and is not integrable. This retains the complex
phase and works at arbitrary positive stable scale. -/
theorem Stable.no_integrable_orbit (h : Stable g β κ) (ht : 0 < t) (hz : 0 ≤ z.re) :
    ¬ Integrable (characteristic g (clock t β) z) ray := by
  intro hi
  apply steady_not_integrable h.scale hz
  apply (h.orbit_pair ht hi).integral_prod_right.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact h.orbit_column hz hr

namespace Stable
#print axioms no_integrable_orbit
end Stable

end Kinetic

end NonLocalLib.Application.H3Fifth
