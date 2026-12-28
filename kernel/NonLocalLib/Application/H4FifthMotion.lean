module

public import NonLocalLib.Application.H4FifthPast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# The first exit from the usual Gaussian increment and natural history hypotheses
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
open Real ProbabilityTheory
namespace Stop
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω × ℝ → ℝ} {M s : ℝ}

/-- Continuous paths with Brownian increments in the normalization
of (3.1). Each future increment is independent of the continuous
history up to its left endpoint. No exit or heat kernel is specified. -/
structure Motion (P : Measure Ω) (X : Ω × ℝ → ℝ) (x : ℝ) : Prop where
  measurable : Measurable X
  start : ∀ᵐ ω ∂P, X (ω,0) = x
  paths : ∀ ω, Continuous (fun r => X (ω,r))
  normal : ∀ s r, 0 ≤ s → s ≤ r →
    P.map (increment X s r) = gaussianReal 0 (2*(r-s)).toNNReal
  independent : ∀ s r, 0 ≤ s → s ≤ r →
    IndepFun (history X paths s) (increment X s r) P

namespace Motion

variable {x : ℝ} (b : Motion P X x)
include b

omit [IsProbabilityMeasure P] in
theorem finite (hM : 0 < M) :
    ∀ᵐ ω ∂P, (outside M (fun r => X (ω,r))).Nonempty := by
  apply escape hM b.measurable
  intro r hr
  simpa only [sub_zero] using b.normal 0 r le_rfl hr

omit [IsProbabilityMeasure P] in
theorem brownian (hM : 0 < M) : Brownian P (time M X) X := by
  classical
  refine ⟨b.measurable,time_meas b.measurable b.paths M,fun _ => first_nonneg _ _,
    Eventually.of_forall b.paths,b.normal,?_⟩
  intro s r hs hr
  let u : Icc 0 s := ⟨s,hs,le_rfl⟩
  let G := fun f : C(Icc 0 s,ℝ) => (f u,if f ∈ stays M s then (1:ℝ) else 0)
  have hg : Measurable G := (ContinuousMap.measurable_eval u).prodMk
    (Measurable.ite (stays_open M s).measurableSet measurable_const measurable_const)
  have hi := (b.independent s r hs hr).comp hg measurable_id
  refine hi.congr ?_ (Eventually.of_forall fun _ => rfl)
  filter_upwards [b.finite hM] with ω hω
  have he : history X b.paths s ω ∈ stays M s ↔ s < time M X ω :=
    (history_mem b.paths s M ω).trans (survives (b.paths ω) hω s).symm
  simp only [G,Function.comp_apply,observed,he]
  rfl

end Motion

omit [IsProbabilityMeasure P] in
-- claim: H4-t3-1@1
/-- The first-exit law used by the interval proof follows from
ordinary Brownian hypotheses. Finiteness is obtained by scaling
a single time marginal and using the absence of Gaussian atoms. -/
theorem exit_interval (hM : 0 < M) {z : Icc 0 M} (b : Motion P X z.val) :
    Interval.Sine.Exit P (time M X) X z := by
  refine ⟨b.brownian hM,b.start,Eventually.of_forall (fun ω _ hr h => prior hr h),?_⟩
  filter_upwards [b.start,b.finite hM] with ω hs he
  exact boundary (b.paths ω) (hs.symm ▸ z.property) he

#print axioms exit_interval

end Stop

end NonLocalLib.Application.H4.Fifth
