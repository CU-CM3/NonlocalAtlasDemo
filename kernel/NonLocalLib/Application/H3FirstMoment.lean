module

public import NonLocalLib.Application.H3Projection
public import NonLocalLib.Application.H3ClockPower
public import NonLocalLib.Application.H3InverseLaw
public import NonLocalLib.Kernel.CriticalMoment
import Mathlib.Tactic.Positivity

/-!
# H3 · The inverse hitting time has infinite inverse mean

Obtain the one-time law from strict passage without assuming a
density. Its inverse moment at every positive time is the divergent
critical moment of the original positive stable variable, rescaled.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Projection

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Application.H3Fifth
open Kinetic Orbit ProbabilityTheory
open InverseClock RandomTime Clock IndependentLimits

variable {Ω W E : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {A : Ω → ℝ → E} {U : W → ℝ → ℝ} {β t : ℝ}

variable {V : W → ℝ → ℝ} (c : Law Q U β)
include c

theorem inverse_law (ht : 0 < t)
    (hp : ∀ w, Path (V w)) (hm : ∀ r ≥ 0, Measurable (fun w => V w r))
    (he : U =ᵐ[Q] V) :
    IdentDistrib (fun w => inverse (V w) t) (fun w => clock t β (U w 1)) Q Q := by
  have h₁ := inverse_measurable hp hm t
  have hv : Measurable (clock t β) := by unfold clock; fun_prop
  have hd := c.eval 1 zero_le_one
  have h₂ : Measurable (fun w => clock t β (U w 1)) := hv.comp hd
  refine ⟨h₁.aemeasurable,h₂.aemeasurable,?_⟩
  apply Measure.ext_of_Iic
  intro r
  rw [Measure.map_apply h₁ measurableSet_Iic,Measure.map_apply h₂ measurableSet_Iic]
  by_cases hr : 0 < r
  · have hh := (c.at_time hr).measure_mem_eq (measurableSet_Ici (a := t))
    apply Eq.trans _ (hh.trans _)
    · apply measure_congr
      filter_upwards [he] with w h
      change inverse (V w) t ≤ r ↔ t ≤ U w r
      rw [h]
      exact (hp w).inverse_le_iff hr.le
    apply measure_congr
    filter_upwards [c.positive] with w hw
    simpa only [rootTime,one_div,Set.mem_preimage,Set.mem_Ici,Set.mem_Iic] using
      (clock_le c.order.1 ht hr hw).symm
  apply measure_congr
  filter_upwards [c.positive] with w hw
  exact iff_of_false ((le_of_not_gt hr).trans_lt ((hp w).inverse_pos ht)).not_ge
    ((le_of_not_gt hr).trans_lt (clock_pos ht hw β)).not_ge

theorem inverse_diverges (h : Separated Unit Q U) (ht : 0 < t)
    (hp : ∀ w, Path (V w)) (hm : ∀ r ≥ 0, Measurable (fun w => V w r))
    (he : U =ᵐ[Q] V) :
    ¬ Integrable (fun w => (inverse (V w) t)⁻¹) Q := by
  intro hi
  have hv : Integrable (fun w => (clock t β (U w 1))⁻¹) Q :=
    ((inverse_law c ht hp hm he).comp (measurable_id.inv)).integrable_iff.mp hi
  apply CriticalMoment.infinite c.order.1 c.order.2 (c.eval _ zero_le_one)
    c.positive (fun _ r => c.laplace h r)
  apply (hv.const_mul (t^β)).congr
  filter_upwards [c.positive] with w hw
  change t^β * ((t/U w 1)^β)⁻¹ = (U w 1)^β
  rw [Real.div_rpow ht.le hw.le,inv_div,mul_div_cancel₀ _ (Real.rpow_pos_of_pos ht β).ne']

#print axioms inverse_diverges

end NonLocalLib.Application.H3.Projection
