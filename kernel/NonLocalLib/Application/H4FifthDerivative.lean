module

public import NonLocalLib.Application.H4FifthRate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Continuity and the sharp time growth bound of the derivative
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

omit [CompleteSpace E] in
theorem tilt_curve (hv : Curve v) : Curve (tilt P U v) := by
  obtain ⟨M,_,hb⟩ := hv.bounded
  let g := fun ω => inverse (U ω) 1 * M
  have hi : Integrable g P := H.finite_mean.mul_const M
  have hm (q : ℝ) : AEStronglyMeasurable
      (fun ω => inverse (U ω) 1 • v (q*inverse (U ω) 1)) P :=
    (H.meas 1).aestronglyMeasurable.smul (H.mul_meas hv.cont q)
  have hh (q : ℝ) : ‖tilt P U v q‖ ≤ ∫ ω, g ω ∂P :=
    norm_integral_le_of_norm_le hi (Eventually.of_forall (H.tilt_bound hb q))
  refine ⟨continuous_iff_continuousAt.mpr ?_,_,(norm_nonneg _).trans (hh 0),hh⟩
  intro q
  refine tendsto_integral_filter_of_dominated_convergence g
    (Eventually.of_forall hm)
    (Eventually.of_forall fun r => Eventually.of_forall (H.tilt_bound hb r)) hi
    (Eventually.of_forall fun ω => ?_)
  exact ((hv.cont.comp (continuous_id.mul continuous_const)).const_smul _).continuousAt

omit [CompleteSpace E] in
theorem derivative (hu : Curve u) (hv : Curve v) (hd : ∀ r > 0, HasDerivAt u (v r) r)
    (ht : 0 < t) : HasDerivAt (mix P U u) (slope P U β v t) t := by
  have hd' := (H.parametric hu hv hd (Real.rpow_pos_of_pos ht β)).scomp t
    (Real.hasDerivAt_rpow_const (p:=β) (Or.inl ht.ne'))
  exact hd'.congr_of_eventuallyEq ((lt_mem_nhds ht).mono fun _ hr => H.expectation hu.cont hr)

omit [CompleteSpace E] in
theorem growth (hv : Curve v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t > 0, ‖slope P U β v t‖ ≤ C*t^(β-1) := by
  obtain ⟨M,hm,hb⟩ := (H.tilt_curve hv).bounded
  have hp := H.order.1
  refine ⟨β*M,mul_nonneg hp.le hm,fun t ht => ?_⟩
  rw [slope,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (hb _) (by positivity)).trans_eq (by ring)

#print axioms derivative
#print axioms growth

end Stable

end NonLocalLib.Application.H4.Fifth
