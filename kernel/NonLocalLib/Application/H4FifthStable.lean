module

public import NonLocalLib.Application.H6Cauchy
public import NonLocalLib.Application.H4
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Stable subordination and the Laplace identity of H4, Section 3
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

/-- Only the one-time transforms and the usual increasing path version
of the stable subordinator are needed for the clock in this proof. -/
structure Stable (P : Measure Ω) (U : Ω → ℝ → ℝ) (β : ℝ) : Prop where
  order : β ∈ Ioo (0:ℝ) 1
  clock : Clock P U (fun a => a^β)

/-- The Caputo symbol including the initial value, p. 980.
The derivative is represented by the curve v. -/
def symbol (β : ℝ) (x : E) (u v : ℝ → E) := ∀ a > 0,
  lap a v = (a^β) • lap a u - (a^(β-1)) • x

/-- A solution in the domain of the infinitesimal generator. -/
structure Evolution (T : ℝ → E →L[ℝ] E) (β : ℝ) (x : E) (u v : ℝ → E) : Prop where
  state : Curve u
  initial : ∀ t ≤ 0, u t = x
  field : Good v
  generator : ∀ t > 0, graph T (u t) (v t)
  equation : symbol β x u v

namespace Stable
variable (H : Stable P U β)
include H

omit [CompleteSpace E] in
theorem transform (hu : Curve u) (ha : 0 < a) :
    lap a (mix P U u) = (a^(β-1)) • lap (a^β) u := by
  rw [image_integral H.clock hu ha,Real.rpow_sub_one ha.ne']

theorem solves (hT : Action T) (hf : graph T x y) :
    Evolution T β x (mix P U (orbit T x)) (mix P U (orbit T y)) := by
  refine ⟨curve H.clock (hT.curve x),?_,(curve H.clock (hT.curve y)).good,
    fun t _ => lift H.clock hT hf t,?_⟩
  · intro t ht
    exact (start H.clock _ ht).trans (hT.start x)
  intro a ha
  rw [H.transform (hT.curve x) ha,H.transform (hT.curve y) ha,
    hT.identity.mp hf _ (Real.rpow_pos_of_pos ha _),smul_sub,smul_comm]

#print axioms solves

end Stable

end NonLocalLib.Application.H4.Fifth
