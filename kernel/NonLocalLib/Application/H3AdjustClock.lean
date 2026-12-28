module

public import NonLocalLib.Application.H3DensityClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · How normalization of the waits changes the clock

Multiplying the constants in (2.3) by a positive a keeps the same
waits. The inverse scale in (3.6) is evaluated at ar and the limiting
subordinator is multiplied by a. This changes its Laplace coefficient.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Resolvent

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Application.H3Fifth Kinetic
open Real Function ProbabilityTheory ShiftResolvent
open InverseClock IndependentLimits Clock PositiveTransform

variable {Ω W E : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {A : Ω → ℝ → E} {U : W → ℝ → ℝ} {μ : Measure E} {p : ℝ → E → ℝ}
    {φ : E → ℂ} {g : ℝ → ℝ} {β κ s t r a : ℝ}

def adjust (a : ℝ) (U : W → ℝ → ℝ) (w : W) (t : ℝ) := a * U w t

omit [IsProbabilityMeasure Q] in
theorem clock_adjust (c : Law Q U β) (ha : 0 < a) :
    Law Q (adjust a U) β := by
  refine ⟨c.order,fun t ht => (c.eval t ht).const_mul a,?_,
    c.positive.mono fun w h => mul_pos ha h,?_,?_⟩
  · filter_upwards [c.paths] with w hw
    refine ⟨by rw [adjust,hw.1,mul_zero],
      fun _ hs _ ht he => mul_le_mul_of_nonneg_left (hw.2.1 hs ht he) ha.le,?_⟩
    exact fun t ht => continuousWithinAt_const.mul (hw.2.2 t ht)
  · intro s t hs ht
    have h := (c.increments _ _ hs ht).comp
      (show Measurable (fun x : ℝ => a*x) from measurable_const.mul measurable_id)
    simpa only [adjust,comp_def,mul_sub,mul_left_comm a ((t-s)^(1/β))] using h
  have h := c.split.comp
    (show Measurable (fun x : ℝ => a*x) from measurable_const.mul measurable_id)
    (show Measurable (fun x : ℝ => a*x) from measurable_const.mul measurable_id)
  simpa only [adjust,comp_def,mul_sub] using h

omit [IsProbabilityMeasure Q] in
theorem free_adjust (h : Jump.Free Q U) (a : ℝ) : Jump.Free Q (adjust a U) := by
  intro I _ s t hs ht z hz
  have hh := (h I s t hs ht z hz).comp
    (show Measurable (fun y : I → ℝ => fun i => a*y i) from
      by fun_prop)
    (show Measurable (fun x : ℝ => a*x) from measurable_const.mul measurable_id)
  simpa only [adjust,comp_def,mul_sub] using hh

theorem scale_adjust (c : Law Q U β) (h : Separated Unit Q U) (ha : 0 < a) :
    clockScale Q (adjust a U) = clockScale Q U * a^β := by
  have hv : PositiveTransform.trans Q (fun w => adjust a U w 1) 1 =
      PositiveTransform.trans Q (fun w => U w 1) a := by
    apply integral_congr_ae
    filter_upwards [c.positive] with w hw
    simp only [adjust,PositiveTransform.eval zero_le_one (mul_pos ha hw).le,
      PositiveTransform.eval ha.le hw.le,one_mul,neg_mul]
  rw [clockScale,hv,clock_laplace c h ha,Real.log_exp,neg_mul,neg_neg]

variable {J : ℕ → Ω → ℝ} {b : ℕ → ℝ} {q : ℝ → ℝ}

theorem adjust_attraction (w : Attracted P Q J b U) (ha : 0 < a)
    (hk : Tendsto (fun r => normal b (q r)*r) atTop (𝓝 1)) :
    Attracted P Q J (fun n => a*b n) (adjust a U) ∧
    Tendsto (fun r => normal (fun n => a*b n) (q (a*r))*r) atTop (𝓝 1) := by
  refine ⟨⟨w.measure,w.nonneg,w.indep,w.dist,fun _ hn => mul_pos ha (w.norm _ hn),?_⟩,?_⟩
  · have ht := w.law.continuous_comp (g := fun x => a*x) (by fun_prop)
    unfold waited
    simpa only [adjust,comp_def,waited,mul_assoc] using ht
  have hv : Tendsto (fun r : ℝ => a*r) atTop atTop := tendsto_id.const_mul_atTop ha
  exact (hk.comp hv).congr fun r => by simp only [comp_apply,normal]; ring

#print axioms clock_adjust
#print axioms free_adjust
#print axioms scale_adjust
#print axioms adjust_attraction

end NonLocalLib.Application.H3.Resolvent
