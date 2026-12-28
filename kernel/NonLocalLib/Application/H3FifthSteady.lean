module

public import NonLocalLib.Application.H3FifthScaleIntegral

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · The time resolvent cannot be integrable in the orbit parameter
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

def steady (κ : ℝ) (z : ℂ) (r : ℝ) := (κ:ℂ) / ((κ:ℂ) + (r:ℂ)*z)

theorem steady_lower (hk : 0 < κ) (hz : 0 ≤ z.re) (hr : 1 ≤ r) :
    r⁻¹ ≤ ‖steady κ z r‖*((κ+‖z‖)/κ) := by
  have hp := zero_lt_one.trans_le hr
  have hn : 0 < ‖(κ:ℂ) + (r:ℂ)*z‖ := by
    apply norm_pos_iff.mpr
    intro h
    have he := congrArg Complex.re h
    simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
      zero_mul,sub_zero,Complex.zero_re] at he
    exact (add_pos_of_pos_of_nonneg hk (mul_nonneg hp.le hz)).ne' he
  have hu : ‖(κ:ℂ) + (r:ℂ)*z‖ ≤ r*(κ+‖z‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hk.le,
      Real.norm_of_nonneg hp.le,mul_add]
    exact add_le_add_left (le_mul_of_one_le_left hk.le hr) _
  rw [steady,norm_div,Complex.norm_real,Real.norm_of_nonneg hk.le]
  field_simp
  exact hu

theorem steady_not_integrable (hk : 0 < κ) (hz : 0 ≤ z.re) :
    ¬ Integrable (steady κ z) ray := by
  intro hi
  have hh : IntegrableOn (steady κ z) (Ioi (1:ℝ)) :=
    IntegrableOn.mono_set hi (Ioi_subset_Ioi zero_le_one)
  apply not_integrableOn_Ioi_inv (a := 1)
  apply (hh.norm.mul_const ((κ+‖z‖)/κ)).mono' measurable_id.inv.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  change ‖r⁻¹‖ ≤ _
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans (le_of_lt hr)))]
  exact steady_lower hk hz (le_of_lt hr)

#print axioms steady_not_integrable

end Kinetic

end NonLocalLib.Application.H3Fifth
