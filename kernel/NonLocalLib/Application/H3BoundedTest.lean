module

public import NonLocalLib.Application.H3FifthProcessDensity
public import NonLocalLib.Kernel.ShiftResolvent
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# H3 · A bounded test along the spatial process

Stationary independent increments give the semigroup rule for every
bounded continuous test. Normalize the test by its supremum norm to
work in the unit ball.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Resolvent

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Application.H3Fifth Kinetic
open Real Function ProbabilityTheory ShiftResolvent

variable {Ω W E : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {A : Ω → ℝ → E} {U : W → ℝ → ℝ} {μ : Measure E} {p : ℝ → E → ℝ}
    {φ : E → ℂ} {g : ℝ → ℝ} {β κ s t r a : ℝ}

def mean (P : Measure Ω) (A : Ω → ℝ → E) (φ : E → ℂ) (t : ℝ) :=
  ∫ ω, φ (A ω (max t 0)) ∂P

def next (P : Measure Ω) (A : Ω → ℝ → E) (r : ℝ) (φ : E → ℂ) (x : E) :=
  ∫ ω, φ (x + A ω r) ∂P

structure Test (φ : E → ℂ) : Prop where
  cont : Continuous φ
  unit : ∀ x, ‖φ x‖ ≤ 1

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem Test.bound (h : Test φ) (Y : Ω → E) :
    ‖∫ ω, φ (Y ω) ∂P‖ ≤ 1 := by
  refine (norm_integral_le_integral_norm _).trans ?_
  exact (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (integrable_const 1) (Eventually.of_forall fun _ => h.unit _)).trans_eq (by simp)

theorem Test.action (h : Test φ) (m : Increments P A) (r : ℝ) : Test (next P A r φ) := by
  refine ⟨continuous_iff_continuousAt.mpr (fun x => ?_),fun x => h.bound (fun ω => x+A ω r)⟩
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun y =>
      (h.cont.measurable.comp ((measurable_const (a := y)).add (m.coordinates r))).aestronglyMeasurable)
    (Eventually.of_forall fun y => Eventually.of_forall fun ω => h.unit _) (integrable_const _)
  exact Eventually.of_forall fun ω =>
    (h.cont.comp (continuous_id'.add (continuous_const (y := A ω r)))).tendsto x

theorem Test.time (h : Test φ) (m : Increments P A) : Continuous (mean P A φ) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hm : Tendsto (fun r : ℝ => max r 0) (𝓝 t) (𝓝[Ici 0] (max t 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_id'.max continuous_const).tendsto _,
      Eventually.of_forall fun _ => le_max_right _ _⟩
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun r =>
      (h.cont.measurable.comp (m.coordinates (max r 0))).aestronglyMeasurable)
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => h.unit _) (integrable_const _)
  filter_upwards [m.continuousAt_ae (le_max_right t 0)] with ω hω
  exact h.cont.continuousAt.tendsto.comp (hω.tendsto.comp hm)

omit [BorelSpace E] [SecondCountableTopology E] in
theorem initial (m : Increments P A) (φ : E → ℂ) : mean P A φ 0 = φ 0 := by
  rw [mean,max_self]
  exact (integral_congr_ae (m.start.mono fun _ he => congrArg φ he)).trans (by simp)

#print axioms Test.time

end NonLocalLib.Application.H3.Resolvent
