module

public import NonLocalLib.Application.H3FifthPowerGrowth

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · No stretched-exponential modulus for a stable time-change orbit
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


open Kinetic
variable {κ : ℝ}

theorem orbit_unit (hg : Stable g β κ) (ht : 0 < t) (hz : 0 ≤ z.re) (hr : 0 < r) :
    ‖characteristic g (clock t β) z r‖ ≤ 1 := by
  refine (norm_integral_le_of_norm_le hg.integrable ?_).trans_eq hg.mass
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hg.positive x hx)]
  have he := damped_norm 0 hr (clock_pos ht hx β).le hz
  simp only [factor,Complex.ofReal_zero,zero_add,neg_zero,zero_mul,exp_zero] at he
  exact mul_le_of_le_one_left (hg.positive x hx) he

theorem orbit_no_decay (hg : Stable g β κ) (hz : 0 ≤ z.re) (ht : 0 < t)
    (hp : 0 < p) (hb : 0 < b) :
    ¬ ∀ᶠ r : ℝ in atTop,
      ‖characteristic g (clock t β) z r‖ ≤ exp (-b*r^p) := by
  intro h
  obtain ⟨R,hR⟩ := eventually_atTop.1 ((eventually_gt_atTop (0:ℝ)).and h)
  have hRp := (hR R le_rfl).1
  have hc : 1 ≤ exp (b*R^p) := Real.one_le_exp_iff.mpr (by positivity)
  have hi : Integrable (fun r : ℝ => exp (-b*r^p)) positive := by
    simpa only [IntegrableOn,positive,Real.rpow_zero,one_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1:ℝ) < 0) hp hb
  have hd : Measurable (clock t β) := by unfold clock; fun_prop
  apply hg.no_integrable_orbit ht hz
  apply (hi.const_mul (exp (b*R^p))).mono'
    (measurable_orbit hg.measurable hd z).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr' : 0 < r := hr
  by_cases hge : R ≤ r
  · exact (hR r hge).2.trans (le_mul_of_one_le_left (exp_pos _).le hc)
  refine (orbit_unit hg ht hz hr').trans ?_
  rw [← exp_add,Real.one_le_exp_iff,neg_mul,← sub_eq_add_neg,sub_nonneg]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr'.le (le_of_not_ge hge) hp.le) hb.le

#print axioms orbit_no_decay

end Orbit

end NonLocalLib.Application.H3Fifth
