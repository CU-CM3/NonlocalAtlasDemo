module

public import NonLocalLib.Application.H3FifthLogarithm

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Exclusion of stretched exponential decay for the mixture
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


theorem measurable_orbit (hg : Measurable g) (hd : Measurable d) (z : ℂ) :
    StronglyMeasurable (characteristic g d z) := by
  have he : Measurable (fun p : ℝ × ℝ =>
      Complex.exp (-((d p.2 : ℂ) * z) * p.1) * (g p.2 : ℂ)) := by fun_prop
  exact he.stronglyMeasurable.integral_prod_right' (ν := positive)

theorem uniform_bound (hg : Tail g β) (hp : ∀ x > 0, 0 ≤ d x) (hz : 0 ≤ z.re) (hr : 0 < r) :
    ‖characteristic g d z r‖ ≤ ∫ x in Ioi (0:ℝ), ‖g x‖ := by
  apply norm_integral_le_of_norm_le hg.integrable.norm
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [norm_mul,Complex.norm_real]
  have he := damped_norm 0 hr (hp _ hx) hz
  simp only [factor,Complex.ofReal_zero,zero_add,neg_zero,zero_mul,exp_zero] at he
  exact mul_le_of_le_one_left (norm_nonneg _) he

theorem impossible_decay (hg : Tail g β) (hz : 0 < z.re) (ht : 0 < t)
    (hβ : 0 < β) (hp : 0 < p) (hb : 0 < b) :
    ¬ ∀ᶠ r : ℝ in atTop,
      ‖characteristic g (clock t β) z r‖ ≤ exp (-b*r^p) := by
  intro h
  obtain ⟨R,hR⟩ := eventually_atTop.1 ((eventually_gt_atTop (0:ℝ)).and h)
  let M := ∫ x in Ioi (0:ℝ), ‖g x‖
  let C := 1 + M*exp (b*R^p)
  have hM : 0 ≤ M := integral_nonneg (fun _ => norm_nonneg _)
  have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  have hi : Integrable (fun r : ℝ => exp (-b*r^p)) positive := by
    simpa only [IntegrableOn,positive,Real.rpow_zero,one_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1:ℝ) < 0) hp hb
  have hd : Measurable (clock t β) := by unfold clock; fun_prop
  apply orbit_not_integrable hg hz ht hβ
  apply (hi.const_mul C).mono' (measurable_orbit hg.measurable hd z).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr' : 0 < r := hr
  by_cases hge : R ≤ r
  · exact (hR r hge).2.trans (le_mul_of_one_le_left (exp_pos _).le hC)
  have h₁ : 1 ≤ exp (b*R^p)*exp (-b*r^p) := by
    rw [← exp_add,Real.one_le_exp_iff,neg_mul]
    exact sub_nonneg.mp (show 0 ≤ (b*R^p + -(b*r^p))-0 by
      have he := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hr'.le (le_of_not_ge hge) hp.le) hb.le
      linarith)
  have h₂ := uniform_bound hg (fun x hx => (clock_pos ht hx β).le) hz.le hr'
  refine h₂.trans ((le_mul_of_one_le_right hM h₁).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (exp_pos _).le

#print axioms impossible_decay

end Orbit

end NonLocalLib.Application.H3Fifth
