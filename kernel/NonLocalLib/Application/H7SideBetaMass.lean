module

public import NonLocalLib.Application.H7SideBeta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positivity and total mass in each section of the Volterra triangle
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.OneSided
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {i : X →ₗ[ℝ] H} {V : Submodule ℝ X}
    {B R W h β δ s α : ℝ} {m : X →ₗ[ℝ] X}
variable [CompleteSpace H] {t p q : ℝ}

namespace Slide
variable (S : Slide H)

theorem beta_pos (hp : p ∈ Ioc (0:ℝ) 1) (hq : q ∈ Ioc (0:ℝ) 1) : 0 < betaValue p q := by
  rw [betaValue,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
  let ν := (volume : Measure ℝ).restrict (Ioo 0 1)
  have h : Integrable (fun r => kernel p r * kernel q (1-r)) ν :=
    (beta_int hp.1 hq.1).1.mono_set Ioo_subset_Ioc_self
  have he : (0:ℝ) < ∫ _ : ℝ, (1:ℝ) ∂ν := by
    simp [ν,Real.volume_real_Ioo]
  refine he.trans_le (integral_mono_ae (integrable_const _) h ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr.1 hr.2.le (sub_nonpos.mpr hp.2))
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (sub_pos.mpr hr.2)
      (sub_le_self _ hr.1.le) (sub_nonpos.mpr hq.2))

abbrev segment := (volume : Measure ℝ).restrict (Ioc 0 1)

def tri (p q r t : ℝ) := (Ioi r).indicator (fun t => kernel p r * kernel q (t-r)) t

theorem tri_int (p : ℝ) (hq : 0 < q) (ht : t ∈ Ioc (0:ℝ) 1) :
    Integrable (tri p q t) segment := by
  apply (integrable_indicator_iff measurableSet_Ioi).mpr
  unfold segment IntegrableOn
  rw [Measure.restrict_restrict measurableSet_Ioi,inter_comm,Ioc_inter_Ioi,max_eq_right ht.1.le]
  have h := (kernel_int hq 0 (1-t)).comp_add_right (-t)
  rw [zero_sub,neg_neg,sub_neg_eq_add,sub_add_cancel] at h
  simpa only [IntegrableOn,sub_eq_add_neg] using (h.const_mul (kernel p t)).1

end Slide

end NonLocalLib.Application.H7.OneSided
