module

public import NonLocalLib.Application.H3ClockPaths
public import NonLocalLib.Application.H3Separated
public import NonLocalLib.Kernel.TransformScale
public import NonLocalLib.Application.H3FifthExponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Laplace transforms with arbitrary stable normalization

Continuity uses a bounded test of the unit law. Independence at a deterministic time split supplies multiplication.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Clock

open MeasureTheory Set Filter Topology
open scoped ENNReal
open ProbabilityTheory Real
open NonLocalLib.Kernel InverseClock
open NonLocalLib.Application.H3Fifth IndependentLimits PositiveTransform

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → ℝ → ℝ} {β : ℝ}

namespace Law
variable (c : Law P U β)
include c

omit [IsProbabilityMeasure P] in
theorem rate {t : ℝ} (ht : 0 < t) :
    trans P (fun ω => U ω 1) (t^(1/β)) = ∫ ω, exp (-U ω t) ∂P := by
  rw [← dilate (c.positive.mono fun _ he => he.le) (Real.rpow_pos_of_pos ht _).le,
    ← PositiveTransform.same (c.at_time ht)]
  apply integral_congr_ae
  filter_upwards [c.rises 0 t le_rfl ht,c.paths] with ω hh e
  rw [e.1] at hh
  rw [PositiveTransform.eval zero_le_one hh.le,neg_one_mul]

theorem continuous_rate :
    Continuous (fun t : ℝ => trans P (fun ω => U ω 1) ((max t 0)^(1/β))) := by
  have he := c.eval 1 zero_le_one
  have hu := c.order.1
  apply continuous_iff_continuousAt.mpr
  intro t
  apply continuousAt_of_dominated (bound := fun _ => (1:ℝ))
  · exact Eventually.of_forall fun _ => ((test _).continuous.measurable.comp he).aestronglyMeasurable
  · refine Eventually.of_forall fun t' => Eventually.of_forall fun ω => ?_
    change ‖exp (-(max ((max t' 0)^(1/β)) 0)*(max (U ω 1) 0))‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (le_max_right _ _)) (le_max_right _ _))
  · exact integrable_const _
  · refine Eventually.of_forall fun ω => ?_
    change ContinuousAt (fun y : ℝ => exp (-(max ((max y 0)^(1/β)) 0)*(max (U ω 1) 0))) t
    fun_prop (disch := positivity)

omit [IsProbabilityMeasure P] in
theorem product (h : Separated Unit P U) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    trans P (fun ω => U ω 1) ((s+t)^(1/β)) =
    trans P (fun ω => U ω 1) (s^(1/β)) * trans P (fun ω => U ω 1) (t^(1/β)) := by
  have hst : s < s+t := lt_add_of_pos_right _ ht
  have hi := h s (s+t) hs.le hst (fun _ => s) (fun _ => ⟨hs.le,le_rfl⟩)
  have hp : IndepFun (fun ω => U ω s) (fun ω => U ω (s+t) - U ω s) P :=
    hi.comp (measurable_pi_apply ()) measurable_id
  have hf : Measurable (fun x : ℝ => exp (-x)) := by fun_prop
  have he := (hp.comp hf hf).integral_mul_eq_mul_integral
    (hf.comp (c.eval s hs.le)).aestronglyMeasurable
    (hf.comp ((c.eval _ (add_pos hs ht).le).sub (c.eval s hs.le))).aestronglyMeasurable
  have hc := c.increments s (s+t) hs.le hst
  rw [add_sub_cancel_left] at hc
  have eq := ((hc.trans (c.at_time ht).symm).comp hf).integral_eq
  rw [c.rate (add_pos hs ht),c.rate hs,c.rate ht]
  simp only [Pi.mul_apply,Function.comp_apply,← exp_add,show ∀ x y : ℝ, -x + -(y-x) = -y by intros; ring] at he
  exact he.trans (congrArg (fun v => _ * v) eq)

#print axioms continuous_rate
#print axioms product

end Law

end NonLocalLib.Application.H3.Clock
