module
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Tactic.Positivity

/-!
# An absolutely continuous representative for a Bochner primitive
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Primitive
open scoped RealInnerProductSpace
open MeasureTheory Filter Set

/-- Dominate total increments by the scalar primitive of the speed.
No differentiation property of the target space is needed here. -/
theorem primitive_ac {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {v : ℝ → H} {a b c : ℝ} (hv : IntervalIntegrable v volume a b)
    (hc : c ∈ uIcc a b) :
    AbsolutelyContinuousOnInterval (fun t => ∫ y in c..t, v y) a b := by
  have h := hv.norm.absolutelyContinuousOnInterval_intervalIntegral hc
  apply squeeze_zero' ?_ ?_ h
  · exact .of_forall fun _ => by positivity
  rw [eventually_inf_principal]
  filter_upwards with E hE
  apply Finset.sum_le_sum
  intro i hi
  have hu := hv.mono_set (uIcc_subset_uIcc hc (hE.1 i hi).1)
  have hw := hv.mono_set (uIcc_subset_uIcc hc (hE.1 i hi).2)
  rw [dist_eq_norm, Real.dist_eq, intervalIntegral.integral_interval_sub_left hu hw,
    intervalIntegral.integral_interval_sub_left hu.norm hw.norm]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

#print axioms primitive_ac

end NonLocalLib.Kernel.Primitive
