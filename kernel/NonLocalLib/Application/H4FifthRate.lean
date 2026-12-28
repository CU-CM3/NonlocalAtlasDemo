module

public import NonLocalLib.Application.H4FifthDilation
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# The ordinary derivative of the stable average on positive times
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

def tilt (P : Measure Ω) (U : Ω → ℝ → ℝ) (v : ℝ → E) (q : ℝ) :=
  ∫ ω, inverse (U ω) 1 • v (q*inverse (U ω) 1) ∂P

def slope (P : Measure Ω) (U : Ω → ℝ → ℝ) (β : ℝ) (v : ℝ → E) (t : ℝ) :=
  (β*t^(β-1)) • tilt P U v (t^β)

namespace Stable
variable (H : Stable P U β)
include H

omit [CompleteSpace E] [IsProbabilityMeasure P] [NormedSpace ℝ E] in
theorem mul_meas (hu : Continuous u) (q : ℝ) :
    AEStronglyMeasurable (fun ω => u (q*inverse (U ω) 1)) P :=
  (hu.stronglyMeasurable.comp_measurable (measurable_const.mul (H.meas 1))).aestronglyMeasurable

omit [CompleteSpace E] [IsProbabilityMeasure P] in
theorem tilt_bound {M : ℝ} (hv : ∀ t, ‖v t‖ ≤ M) (q : ℝ) (ω : Ω) :
    ‖inverse (U ω) 1 • v (q*inverse (U ω) 1)‖ ≤ inverse (U ω) 1 * M := by
  have hn := (H.clock.paths ω).inverse_nonneg 1
  rw [norm_smul,Real.norm_of_nonneg hn]
  exact mul_le_mul_of_nonneg_left (hv _) hn

omit [CompleteSpace E] in
theorem parametric (hu : Curve u) (hv : Curve v)
    (hd : ∀ r > 0, HasDerivAt u (v r) r) {q : ℝ} (hq : 0 < q) :
    HasDerivAt (fun w : ℝ => ∫ ω, u (w*inverse (U ω) 1) ∂P) (tilt P U v q) q := by
  obtain ⟨M,_,hb⟩ := hv.bounded
  obtain ⟨B,_,h⟩ := hu.bounded
  have hi : Integrable (fun ω => u (q*inverse (U ω) 1)) P :=
    (integrable_const B).mono' (H.mul_meas hu.cont _) (Eventually.of_forall fun _ => h _)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun z ω => u (z*inverse (U ω) 1))
    (F':=fun z ω => inverse (U ω) 1 • v (z*inverse (U ω) 1))
    (Ioi_mem_nhds hq) (Eventually.of_forall (H.mul_meas hu.cont)) hi
    ((H.meas 1).aestronglyMeasurable.smul (H.mul_meas hv.cont _))
    (Eventually.of_forall fun ω z _ => H.tilt_bound hb z ω) (H.finite_mean.mul_const M) ?_).2
  filter_upwards with ω
  intro z hz
  have h₁ := (H.clock.paths ω).inverse_pos zero_lt_one
  have h₂ := (hd _ (mul_pos (show (0:ℝ)<z from hz) h₁)).scomp z
    ((hasDerivAt_id' z).mul_const (inverse (U ω) 1))
  simpa only [Function.comp_def,one_mul] using h₂

#print axioms parametric

end Stable

end NonLocalLib.Application.H4.Fifth
