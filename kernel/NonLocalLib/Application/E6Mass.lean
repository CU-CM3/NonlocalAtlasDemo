module

public import NonLocalLib.Kernel.CutoffDilation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# De Pablo, Quirós, Rodríguez and Vázquez, Theorem 9.3, PDF pp. 31–33

Start with the time-integrated cutoff bound from (9.2) and the dilation
in (9.3). D is the image of the unit cutoff and F is the magnitude of the
space-time solution. The time factor can be the restricted Lebesgue measure
on any finite time interval. A vanishing-pairing argument also handles
equality in the critical dimensional bound.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6
open NonLocalLib.Kernel.Cutoff MeasureTheory Filter Real Module Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    {D u f : E → ℝ} {F : E × Y → ℝ} {φ : ℕ → E → ℝ} {R : ℕ → ℝ} {σ m M : ℝ}

-- archived version: E6-t9-3@2
/-- Conservation for 0 < m < 1 and N(1−m) ≤ σ, including the critical
endpoint. This is an alternative last step using a scaled Young inequality
on space-time. The auxiliary resolvent estimates on p. 32 remain separate. We require the integrated weak test, integrable traces, an integrable
space-time density and explicit bounds on the cutoff image. -/
theorem criticalMass (hu : Integrable u μ) (hf : Integrable f μ)
    (hφ : Exhausts μ φ) (hR : ∀ n, 1 ≤ R n) (hl : Tendsto R atTop atTop)
    (hσ : 0 < σ) (hm : 0 < m) (hm1 : m < 1)
    (dim : (finrank ℝ E : ℝ) * (1-m) ≤ σ)
    (hD : ∀ x, |D x| ≤ M) (hi : Integrable D μ)
    (hF : Integrable F (μ.prod ν)) (hn : ∀ z, 0 ≤ F z)
    (test : ∀ n, |change μ φ u f n| ≤
      ∫ z, F z ^ m * dilate σ (R n) D z.1 ∂(μ.prod ν)) :
    (∫ x, u x ∂μ) = ∫ x, f x ∂μ := by
  have hp : 0 ≤ 1 / (1-m) - 1 := by
    apply sub_nonneg.mpr
    rw [le_div_iff₀ (sub_pos.mpr hm1)]
    linarith
  have hq : Integrable (fun x => |D x| ^ (1 / (1-m))) μ := by
    refine (hi.abs.const_mul (M ^ (1/(1-m)-1))).mono'
      ((continuous_rpow_const (by linarith : 0 ≤ 1 / (1-m))).comp_aestronglyMeasurable
        hi.abs.aestronglyMeasurable) ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
    have e := Real.rpow_add_of_nonneg (abs_nonneg (D x)) hp zero_le_one
    rw [sub_add_cancel, rpow_one] at e
    rw [e]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow (abs_nonneg _) (hD x) hp) (abs_nonneg _)
  exact recover hφ hu hf (criticalDilation hR hl hσ hm hm1 dim hD hq hF hn hi)
    (Eventually.of_forall test)
#print axioms criticalMass

-- archived version: E6-t9-3@2
/-- The integrable-power branch, covering m ≥ 1 for bounded solutions with
finite space-time mass. Only integrability of the power is needed. The weak
cutoff inequality is an input and the integral limit is proved directly. -/
theorem integrablePowerMass (hu : Integrable u μ) (hf : Integrable f μ)
    (hφ : Exhausts μ φ) (hR : ∀ n, 1 ≤ R n) (hl : Tendsto R atTop atTop)
    (hσ : 0 < σ) (hD : ∀ x, |D x| ≤ M) (hi : Integrable D μ)
    (hp : Integrable (fun z => |F z| ^ m) (μ.prod ν))
    (test : ∀ n, |change μ φ u f n| ≤
      ∫ z, |F z| ^ m * dilate σ (R n) D z.1 ∂(μ.prod ν)) :
    (∫ x, u x ∂μ) = ∫ x, f x ∂μ := by
  have hlim : Tendsto (fun n => ∫ z, |F z| ^ m * dilate σ (R n) D z.1 ∂(μ.prod ν))
      atTop (𝓝 (∫ _ : E × Y, (0:ℝ) ∂(μ.prod ν))) := by
    have hr : ∀ n, 0 < R n := fun n => zero_lt_one.trans_le (hR n)
    have meas : ∀ n, Integrable (fun z : E × Y => dilate σ (R n) D z.1) (μ.prod ν) :=
      fun n => (((hi.comp_smul (inv_ne_zero (hr n).ne')).abs).const_mul _).comp_fst ν
    refine tendsto_integral_of_dominated_convergence (fun z => |F z|^m * M)
      (fun n => hp.aestronglyMeasurable.mul (meas n).aestronglyMeasurable)
      (hp.mul_const M) ?_ ?_
    · intro n
      refine Eventually.of_forall fun z => ?_
      have h := dilation_nonneg (σ := σ) (D := D) (hr n) z.1
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (rpow_nonneg (abs_nonneg _) _) h)]
      apply mul_le_mul_of_nonneg_left _ (rpow_nonneg (abs_nonneg _) _)
      exact (mul_le_of_le_one_left (abs_nonneg _)
        (rpow_le_one_of_one_le_of_nonpos (hR n) (neg_nonpos.mpr hσ.le))).trans (hD _)
    · refine Eventually.of_forall fun z => ?_
      simpa using (limit_dilation hl hσ hD z.1).const_mul (|F z|^m)
  rw [integral_zero] at hlim
  exact recover hφ hu hf hlim (Eventually.of_forall test)
#print axioms integrablePowerMass

end NonLocalLib.Application.E6
