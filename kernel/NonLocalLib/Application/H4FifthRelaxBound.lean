module

public import NonLocalLib.Application.H4FifthRelax
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# A uniform resolvent bound for the fractional relaxation
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → ℝ → ℝ} {β a t : ℝ}
open Real
namespace Modes
variable {μ : ℕ → ℝ} {a b : ℕ → ℝ}

variable {c : ℝ}

theorem relax_lap_lower (H : Stable P U β) (hc : 0 ≤ c) (ht : 0 < t) :
    t * (exp (-1) * relax P U c t) ≤ lap (1/t) (relax P U c) := by
  let w := weighted (1/t) (relax P U c)
  have hi : IntegrableOn w (Ioi 0) := (relax_curve H hc).good _ (by positivity)
  have h₁ : ∀ r, 0 ≤ w r := fun r => mul_nonneg (exp_pos _).le (relax_pos _ _)
  have h₂ : ∀ r ∈ Ioc (0:ℝ) t, exp (-1) * relax P U c t ≤ w r := by
    intro r hr
    have he : -1 ≤ -(1/t) * r := by
      rw [neg_mul,neg_le_neg_iff,one_div,← div_eq_inv_mul,div_le_one ht]
      exact hr.2
    exact mul_le_mul (exp_le_exp.mpr he) (relax_antitone H hc hr.2)
      (relax_pos _ _) (exp_pos _).le
  calc
    _ = ∫ _r in Ioc 0 t, exp (-1) * relax P U c t := by
      rw [setIntegral_const,Real.volume_real_Ioc_of_le ht.le,sub_zero,smul_eq_mul]
    _ ≤ ∫ r in Ioc 0 t, w r := by
      apply integral_mono_ae (integrable_const _) (hi.mono_set Ioc_subset_Ioi_self)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact h₂ r hr
    _ ≤ _ := setIntegral_mono_set hi (Eventually.of_forall h₁)
      (Eventually.of_forall Ioc_subset_Ioi_self)

-- claim: H4-t3-1@1
/-- The uniform bound used in the spatial regularity estimate after
(3.13), derived from the stable law rather than assumed. -/
theorem relax_bound (H : Stable P U β) (hc : 0 ≤ c) (ht : 0 < t) :
    relax P U c t ≤ exp 1 / (1 + c*t^β) := by
  have h := relax_lap_lower H hc ht
  have hp := Real.rpow_pos_of_pos ht β
  have ha : 0 < 1/t := by positivity
  rw [relax_lap H hc ha,Real.rpow_sub_one ha.ne',one_div,Real.inv_rpow ht.le,exp_neg] at h
  have he : 0 < 1 + c*t^β := by positivity
  have hg : 0 < (t^β)⁻¹+c := by positivity
  field_simp at h ⊢
  linarith

#print axioms relax_bound

end Modes

end NonLocalLib.Application.H4.Fifth
