module

public import NonLocalLib.Application.E6ContinueBackward
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Integrated comparison from backward time increments

Integrate first and send the time step to zero afterwards. Continuity
of the scalar entropy yields the endpoint values without assuming any
time differentiability of the underlying weak solution.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Entropy

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {a b t s h δ : ℝ}

variable {F D : ℝ → ℝ}

theorem end_limit (hF : Continuous F) (t : ℝ) :
    Tendsto (fun h => h⁻¹ * ∫ r in t-h..t, F r) (𝓝[>] (0:ℝ)) (𝓝 (F t)) := by
  have hd := intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable (0:ℝ) t)
    hF.stronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt
  have hn : Tendsto Neg.neg (𝓝[>] (0:ℝ)) (𝓝[<] 0) := by
    simpa only [neg_zero] using (tendsto_neg_nhdsGT (a := (0:ℝ)))
  apply (hd.tendsto_slope_zero_left.comp hn).congr'
  refine Eventually.of_forall fun h => ?_
  simp only [Function.comp_apply,← sub_eq_add_neg,smul_eq_mul,inv_neg]
  rw [intervalIntegral.integral_interval_sub_left (hF.intervalIntegrable _ _)
    (hF.intervalIntegrable _ _),intervalIntegral.integral_symm (t-h),neg_mul,mul_neg,neg_neg]

theorem integrated_limit (hF : Continuous F) (hab : a ≤ b) :
    Tendsto (fun h => h⁻¹ * ∫ t in Ioc a b, F t-F (t-h))
      (𝓝[>] (0:ℝ)) (𝓝 (F b-F a)) := by
  apply ((end_limit hF b).sub (end_limit hF a)).congr'
  refine Eventually.of_forall fun h => ?_
  have hi := hF.intervalIntegrable (μ := volume)
  have hj : Continuous (fun t => F (t-h)) := hF.comp (continuous_id.sub continuous_const)
  simp only
  rw [← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_sub (hi a b) (hj.intervalIntegrable a b),
    intervalIntegral.integral_comp_sub_right F h,← mul_sub]
  congr 1
  linarith only [intervalIntegral.integral_add_adjacent_intervals (hi (a-h) a) (hi a b),
    intervalIntegral.integral_add_adjacent_intervals (hi (a-h) (b-h)) (hi (b-h) b)]

theorem integrate_error (G : Lp Y 2 (volume : Measure ℝ)) (hδ : 0 < δ)
    (hF : Continuous F) (hD : Continuous D) (hab : a ≤ b)
    (he : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᵐ t ∂volume.restrict (Ioc a b),
      F t-F (t-h) ≤ D t*h+δ⁻¹*error G h t) :
    F b-F a ≤ ∫ t in Ioc a b, D t := by
  apply le_of_forall_pos_le_add
  intro ε hε
  apply le_of_tendsto (integrated_limit hF hab)
  filter_upwards [self_mem_nhdsWithin,he,error_small G a b (mul_pos hδ hε)] with h hh h₁ h₂
  have hh' : 0 < h := hh
  have hi : IntegrableOn (fun t => F t-F (t-h)) (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
      ((hF.sub (hF.comp (continuous_id.sub continuous_const))).intervalIntegrable _ _)
  have hj : IntegrableOn D (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hD.intervalIntegrable _ _)
  have hk := (error_control G hh' a b).1
  have hl : IntegrableOn (fun t => D t*h+δ⁻¹*error G h t) (Ioc a b) volume :=
    (Integrable.mul_const hj h).add (Integrable.const_mul hk δ⁻¹)
  have hs := integral_mono_ae hi hl h₁
  rw [integral_add (Integrable.mul_const hj h) (Integrable.const_mul hk δ⁻¹),
    integral_const_mul,integral_mul_const] at hs
  have hp := mul_le_mul_of_nonneg_left h₂ (inv_nonneg.mpr hδ.le)
  rw [mul_assoc δ ε h,inv_mul_cancel_left₀ hδ.ne'] at hp
  rw [inv_mul_le_iff₀ hh']
  linarith only [hp,hs]

#print axioms integrate_error

end Entropy

end NonLocalLib.Application.E6Continue
