module

public import NonLocalLib.Application.H4FifthProfile
public import NonLocalLib.Application.H4FifthBeta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# The time-scaled integral for the exact Caputo derivative
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ → E →L[ℝ] E} {x y : E} {u v : ℝ → E}
variable {β t a : ℝ}

def capIntegrand (β : ℝ) (v : ℝ → E) (t r : ℝ) :=
  factor β r • v ((t-t*r)^β)

omit [CompleteSpace E] in
theorem capIntegrand_meas (hv : Curve v) (hβ : β ∈ Ioo (0:ℝ) 1) (t : ℝ) :
    AEStronglyMeasurable (capIntegrand β v t) (volume.restrict (Ioo 0 1)) := by
  have hc : Continuous (fun r : ℝ => v ((t-t*r)^β)) :=
    hv.cont.comp ((continuous_const.sub (continuous_const.mul continuous_id)).rpow_const
      (fun _ => Or.inr hβ.1.le))
  exact (factor_integrable hβ).aestronglyMeasurable.smul hc.aestronglyMeasurable

omit [CompleteSpace E] in
theorem capIntegrand_bound {M : ℝ} (hb : ∀ s, ‖v s‖ ≤ M) (t r : ℝ) :
    ‖capIntegrand β v t r‖ ≤ ‖factor β r‖ * M := by
  rw [capIntegrand,norm_smul]
  exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)

omit [CompleteSpace E] in
theorem capIntegrand_scale (ht : 0 < t) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    t • (kernel β (t*r) • profile β v (t-t*r)) = capIntegrand β v t r := by
  rw [profile,smul_smul (kernel _ _),smul_smul,factor_rescale ht hr]
  rfl

omit [CompleteSpace E] in
theorem caputo_finite (hv : Curve v) (hβ : β ∈ Ioo (0:ℝ) 1) (ht : 0 < t) :
    IntervalIntegrable (fun r => kernel β r • profile β v (t-r)) volume 0 t := by
  obtain ⟨M,_,hb⟩ := hv.bounded
  have hi : IntegrableOn (capIntegrand β v t) (Ioo 0 1) :=
    ((factor_integrable hβ).norm.mul_const M).mono'
      (capIntegrand_meas hv hβ t) (Eventually.of_forall (capIntegrand_bound hb t))
  rw [← IntervalIntegrable.comp_mul_left_iff ht.ne',zero_div,div_self ht.ne',
    intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,integrableOn_Ioc_iff_integrableOn_Ioo]
  refine (hi.smul t⁻¹).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  change t⁻¹ • capIntegrand β v t r = _
  rw [← capIntegrand_scale ht hr,inv_smul_smul₀ ht.ne']

omit [CompleteSpace E] in
theorem caputo_scale (ht : 0 < t) :
    conv (kernel β) (profile β v) t = ∫ r in Ioo 0 1, capIntegrand β v t r := by
  have he := intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=1)
    (fun r => kernel β r • profile β v (t-r)) t
  rw [mul_zero,mul_one] at he
  rw [conv,← he,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,
    ← integral_smul]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ hr => capIntegrand_scale ht hr

#print axioms caputo_finite
#print axioms caputo_scale

end NonLocalLib.Application.H4.Fifth
