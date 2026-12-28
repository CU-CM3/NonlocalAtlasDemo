module

public import NonLocalLib.Application.H4FifthUniqueness
public import NonLocalLib.Application.H4FifthDerivative
public import NonLocalLib.Application.H4FifthCaputo
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# The fractional equation with the integral Caputo operator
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

theorem orbit_derivative (hT : Action T) (hf : graph T x y) (ht : 0 < t) :
    HasDerivAt (orbit T x) (orbit T y t) t := by
  refine ((prim_deriv (hT.strong y) t).add_const x).congr_of_eventuallyEq ?_
  exact (lt_mem_nhds ht).mono fun _ hs => (sub_eq_iff_eq_add.mp (hT.primitive hf hs.le).symm)

namespace Stable

-- claim: H4-t3-6@1
/-- The order-β equation (3.19) for the generator of a bounded
strongly continuous killed semigroup. The singular Caputo integral
is absolutely convergent at both ends at every positive time. -/
theorem fractional (H : Stable P U β) (hT : Action T) (hf : graph T x y) :
    let u := mix P U (orbit T x)
    let v := mix P U (orbit T y)
    let d := slope P U β (orbit T y)
    Curve u ∧ Curve v ∧ u 0 = x ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ t > 0, ‖d t‖ ≤ C*t^(β-1)) ∧
    ∀ t > 0, HasDerivAt u (d t) t ∧ ContinuousAt d t ∧
      IntervalIntegrable (fun r => kernel β r • d (t-r)) volume 0 t ∧
      conv (kernel β) d t = v t ∧ graph T (u t) (v t) := by
  have q := H.solves hT hf
  have hv := curve H.clock (hT.curve y)
  have hi := H.tilt_curve (hT.curve y)
  have hd := fun t ht => H.derivative (hT.curve x) (hT.curve y)
    (fun _ => orbit_derivative hT hf) (t:=t) ht
  have he : symbol β (mix P U (orbit T x) 0) (mix P U (orbit T x))
      (mix P U (orbit T y)) := by rw [q.initial _ le_rfl]; exact q.equation
  exact ⟨q.state,hv,q.initial _ le_rfl,H.growth (hT.curve y),
    fun t ht => ⟨hd t ht,profile_cont hi.cont ht,caputo_finite hi H.order ht,
      caputo_eq q.state hi hv hd H.order he ht,q.generator t ht⟩⟩

#print axioms fractional

end Stable

end NonLocalLib.Application.H4.Fifth
