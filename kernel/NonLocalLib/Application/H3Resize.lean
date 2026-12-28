module

public import NonLocalLib.Application.H3AdjustClock
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# H3 · The density under a change of units

Push forward the actual unit-time law, taking account of the
Jacobian. The density and the exponent now refer to the same clock.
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

def resized (a : ℝ) (g : ℝ → ℝ) (x : ℝ) := g (x/a)/a

theorem adjusted_density (c : Law Q U β) (h : Separated Unit Q U)
    (hg : UnitDensity Q U g) (ha : 0 < a) :
    UnitDensity Q (adjust a U) (resized a g) := by
  have hm : Measurable (resized a g) :=
    (hg.measurable.comp (measurable_id.div_const _)).div_const _
  have hp (x : ℝ) (hx : 0 < x) := div_nonneg (hg.positive _ (div_pos hx ha)) ha.le
  refine ⟨hm,hp,?_⟩
  have hi : Integrable (resized a g) ray := by
    have ht := integrableOn_Ioi_comp_mul_left_iff (resized a g) 0 ha
    rw [mul_zero] at ht
    apply ht.mp
    simp only [resized,mul_div_cancel_left₀ _ ha.ne']
    exact (hg.stable c h).integrable.div_const a
  have := isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
  have hx : Measurable (fun x : ℝ => a*x) := measurable_const.mul measurable_id
  change Q.map ((fun x : ℝ => a*x) ∘ (fun w => U w 1)) = _
  rw [← Measure.map_map hx (c.eval _ zero_le_one),hg.law]
  have := isFiniteMeasure_withDensity_ofReal (hg.stable c h).integrable.hasFiniteIntegral
  apply ext_tests
  intro φ hφ _
  rw [integral_map hx.aemeasurable hφ.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hg.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  let f (x : ℝ) := (ENNReal.ofReal (resized a g x)).toReal • φ x
  have hv := integral_comp_mul_left_Ioi' f 0 ha
  rw [mul_zero,← integral_smul] at hv
  apply Eq.trans _ hv
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  simp only [f,ENNReal.toReal_ofReal (hg.positive x hx),
    ENNReal.toReal_ofReal (div_nonneg (hg.positive x hx) ha.le),smul_smul,
    resized,mul_div_cancel_left₀ _ ha.ne',mul_div_cancel₀ _ ha.ne']

#print axioms adjusted_density

end NonLocalLib.Application.H3.Resolvent
