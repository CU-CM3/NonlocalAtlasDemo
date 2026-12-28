module

public import NonLocalLib.Application.H3GeneralEquation
public import NonLocalLib.Application.H3FirstMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# H3 · Reading the stable scale from the original clock

The symmetric notation gβ does not set a scale by itself. Extract
the coefficient from the actual unit-time Laplace transform and
identify it at every positive argument. The supplied function only
needs to be a density of the given law.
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

def clockScale (Q : Measure W) (U : W → ℝ → ℝ) :=
  -Real.log (PositiveTransform.trans Q (fun w => U w 1) 1)

structure UnitDensity (Q : Measure W) (U : W → ℝ → ℝ) (g : ℝ → ℝ) : Prop where
  measurable : Measurable g
  positive : ∀ x > 0, 0 ≤ g x
  law : Q.map (fun w => U w 1) = ray.withDensity (fun x => ENNReal.ofReal (g x))

theorem clock_scale_pos (c : Law Q U β) : 0 < clockScale Q U := by
  have hz : PositiveTransform.trans Q (fun w => U w 1) 0 = 1 := by
    have ht (x : ℝ) : test 0 x = 1 := by
      change exp (-(max 0 0)*(max x 0)) = 1
      simp
    simp [PositiveTransform.trans,ht]
  have hm := c.eval 1 zero_le_one
  have he := PositiveTransform.strict hm c.positive le_rfl zero_lt_one
  exact neg_pos.mpr (Real.log_neg (PositiveTransform.pos hm _) (he.trans_eq hz))

theorem clock_laplace (c : Law Q U β) (h : Separated Unit Q U) (hs : 0 < s) :
    PositiveTransform.trans Q (fun w => U w 1) s = exp (-(clockScale Q U)*s^β) := by
  have hv := c.laplace h (Real.rpow_pos_of_pos hs β)
  rw [one_div,Real.rpow_rpow_inv hs.le c.order.1.ne'] at hv
  rw [hv,clockScale,neg_neg,Real.rpow_def_of_pos (PositiveTransform.pos (c.eval _ zero_le_one) _)]

omit [IsProbabilityMeasure Q] in
theorem UnitDensity.integral (hg : UnitDensity Q U g) (c : Law Q U β) (hs : 0 ≤ s) :
    (∫ x in Ioi (0:ℝ), exp (-s*x)*g x) = PositiveTransform.trans Q (fun w => U w 1) s := by
  rw [PositiveTransform.trans,
    ← integral_map (c.eval 1 zero_le_one).aemeasurable (test s).continuous.aestronglyMeasurable,
    hg.law,integral_withDensity_eq_integral_toReal_smul hg.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [ENNReal.toReal_ofReal (hg.positive x hx),smul_eq_mul,PositiveTransform.eval hs (le_of_lt hx),
    mul_comm]

theorem UnitDensity.stable (hg : UnitDensity Q U g) (c : Law Q U β) (h : Separated Unit Q U) :
    Stable g β (clockScale Q U) := by
  have ht (x : ℝ) : test 0 x = 1 := by
    change exp (-(max 0 0)*(max x 0)) = 1
    simp
  have hm : (∫ x in Ioi (0:ℝ), g x) = 1 := by
    simpa [PositiveTransform.trans,ht] using hg.integral c (le_refl (0:ℝ))
  refine ⟨c.order.1,c.order.2,clock_scale_pos c,hg.measurable,hg.positive,?_,hm,
    fun s hs => (hg.integral c hs.le).trans (clock_laplace c h hs)⟩
  by_contra he
  rw [integral_undef he] at hm
  exact zero_ne_one hm

#print axioms UnitDensity.stable

end NonLocalLib.Application.H3.Resolvent
