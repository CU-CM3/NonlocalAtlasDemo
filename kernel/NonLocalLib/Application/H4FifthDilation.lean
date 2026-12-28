module

public import NonLocalLib.Application.H4FifthUnitTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Dilation of the inverse process at every positive time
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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ → E →L[ℝ] E} {x y : E} {u v : ℝ → E}

namespace Stable
variable (H : Stable P U β)
include H

theorem rescale (ht : 0 < t) :
    P.map (fun ω => inverse (U ω) t) =
      P.map (fun ω => t^β * inverse (U ω) 1) := by
  let f := fun x : ℝ => t^β * x
  have hf : Measurable f := measurable_const.mul measurable_id
  have he := congrArg (Measure.map f) (H.scaling zero_lt_one)
  rw [Measure.map_map hf (H.meas 1),Measure.map_map hf
    (show Measurable (fun ω => (1 / U ω 1)^β) from
      (measurable_const.div (H.clock.meas 1 zero_le_one)).pow_const β)] at he
  rw [H.scaling ht]
  apply Eq.trans _ he.symm
  refine congrArg (Measure.map · P) ?_
  funext ω
  rw [Function.comp_apply,show t / U ω 1 = t * (1/U ω 1) by ring,
    Real.mul_rpow ht.le (div_nonneg zero_le_one (H.first_pos ω).le)]

omit [CompleteSpace E] in
theorem expectation (hu : Continuous u) (ht : 0 < t) :
    mix P U u t = ∫ ω, u (t^β * inverse (U ω) 1) ∂P := by
  have hm : Measurable (fun ω => t^β * inverse (U ω) 1) :=
    measurable_const.mul (H.meas 1)
  rw [mix,← integral_map (H.meas t).aemeasurable hu.aestronglyMeasurable,
    H.rescale ht, integral_map hm.aemeasurable hu.aestronglyMeasurable]

#print axioms expectation

end Stable

end NonLocalLib.Application.H4.Fifth
