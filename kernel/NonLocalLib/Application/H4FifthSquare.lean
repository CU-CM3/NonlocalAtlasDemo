module

public import NonLocalLib.Application.H4FifthHalf
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Passing from order one half to the square of the generator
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
variable (H : Stable P U (1/2))
include H

theorem square_lap (hT : Action T) (hf : graph T x y) (ha : 0 < a) :
    graph T (lap a (mix P U (orbit T y)))
      (lap a (fun t => slope P U (1/2) (orbit T y) t - kernel (1/2) t • y)) := by
  have hu := H.solves hT hf
  have hi : Good (slope P U (1/2) (orbit T y)) :=
    profile_good (H.tilt_curve (hT.curve y)) H.order.1
  have hd := fun t ht => H.derivative (hT.curve x) (hT.curve y)
    (fun _ => orbit_derivative hT hf) (t:=t) ht
  rw [lap_sub ha hi (forcing_good y),derivative_lap hu.state hi hd ha,
    hu.initial _ le_rfl,forcing_lap y ha,H.transform (hT.curve y) ha,
    H.transform (hT.curve x) ha,half_algebra _ _ _ ha,
    ← hT.identity.mp hf _ (Real.rpow_pos_of_pos ha _)]
  exact scale_graph (resolvent_graph hT y (Real.rpow_pos_of_pos ha _)) _

theorem square (hT : Action T) (hf : graph T x y) (ht : 0 < t) :
    graph T (mix P U (orbit T y) t)
      (slope P U (1/2) (orbit T y) t - kernel (1/2) t • y) := by
  have hv := curve H.clock (hT.curve y)
  have hh := H.tilt_curve (hT.curve y)
  have hi : Good (slope P U (1/2) (orbit T y)) := profile_good hh H.order.1
  have hc : ContinuousAt (slope P U (1/2) (orbit T y)) t := profile_cont hh.cont ht
  exact lap_graph hT hv.good (hi.sub (forcing_good y)) hv.cont.continuousAt
    (hc.sub ((half_cont ht).smul continuousAt_const)) (fun _ => H.square_lap hT hf) ht

-- claim: H4-t4-4@1
/-- The fourth-order generator equation (4.14) on the entire positive
time axis. The starting vector is only required in the domain of L.
Membership of the solution in the domain of L² is proved. -/
theorem fourth_order (hT : Action T) (hf : graph T x y) :
    let u := mix P U (orbit T x)
    let v := mix P U (orbit T y)
    Curve u ∧ Curve v ∧ u 0 = x ∧ v 0 = y ∧ ∀ t > 0,
      graph T (u t) (v t) ∧ ∃ w : E, graph T (v t) w ∧
        HasDerivAt u ((1 / Real.sqrt (Real.pi*t)) • y + w) t := by
  have h := H.fractional hT hf
  refine ⟨h.1,h.2.1,h.2.2.1, (start H.clock _ le_rfl).trans (hT.start _), fun t ht =>
    ⟨(h.2.2.2.2 t ht).2.2.2.2,_,H.square hT hf ht,?_⟩⟩
  rw [← half_value ht,add_sub_cancel]
  exact (h.2.2.2.2 t ht).1

#print axioms fourth_order

end Stable

end NonLocalLib.Application.H4.Fifth
