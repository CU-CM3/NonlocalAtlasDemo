module

public import NonLocalLib.Application.H3FifthExponential
public import NonLocalLib.Application.H3FifthSelection
public import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Continuity in operational time of the spatial characteristic function
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
open Real
namespace Kinetic
variable {g : ℝ → ℝ} {κ a y : ℝ} {z : ℂ}

open Function
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {A : Ω → ℝ → E} {k : E →+ ℝ} {μ : Measure E}
    {p : ℝ → E → ℝ}

/-- The path and increment properties of operator Lévy motion used below.
Paths on negative times can be extended constantly. -/
structure Increments (P : Measure Ω) (A : Ω → ℝ → E) : Prop where
  paths : ∀ ω, IsCadlag (A ω)
  coordinates : ∀ t, Measurable (fun ω => A ω t)
  start : ∀ᵐ ω ∂P, A ω 0 = 0
  stationary : Change.Stationary P A
  independent : ∀ t > 0, ∀ r > 0,
    IndepFun (fun ω => A ω t) (fun ω => A ω (t+r) - A ω t) P

def fourierTime (P : Measure Ω) (A : Ω → ℝ → E) (k : E →+ ℝ) (t : ℝ) :=
  ∫ ω, wave k (A ω (max t 0)) ∂P

theorem Increments.continuousAt_ae (h : Increments P A) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂P, ContinuousWithinAt (A ω) (Ici 0) t := by
  rcases eq_or_lt_of_le ht with rfl|hp
  · exact Eventually.of_forall fun ω =>
      continuousWithinAt_Ioi_iff_Ici.mp ((h.paths ω).isRightContinuous 0)
  filter_upwards [Change.no_fixed h.paths h.coordinates h.start h.stationary hp] with ω hω
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_iff_continuous_left_right.mpr
  obtain ⟨l,hl⟩ := (h.paths ω).tendsto_nhdsLT t
  rw [leftLim_eq_of_tendsto hl] at hω
  rw [hω] at hl
  exact ⟨continuousWithinAt_Iio_iff_Iic.mp hl,
    continuousWithinAt_Ioi_iff_Ici.mp ((h.paths ω).isRightContinuous t)⟩

theorem Increments.continuous_time (h : Increments P A) (hk : Continuous k) :
    Continuous (fourierTime P A k) := by
  have hφ : Continuous (wave k) := by unfold wave; fun_prop
  apply continuous_iff_continuousAt.mpr
  intro t
  have hm : Tendsto (fun r : ℝ => max r 0) (𝓝 t) (𝓝[Ici 0] (max t 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_id'.max continuous_const).tendsto _,
      Eventually.of_forall fun _ => le_max_right _ _⟩
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun r =>
      (hφ.measurable.comp (h.coordinates (max r 0))).aestronglyMeasurable)
    (Eventually.of_forall fun r => Eventually.of_forall fun ω =>
      (wave_norm k (A ω (max r 0))).le) (integrable_const _)
  filter_upwards [h.continuousAt_ae (le_max_right t 0)] with ω hω
  exact hφ.continuousAt.tendsto.comp (hω.tendsto.comp hm)

#print axioms Increments.continuous_time

end Kinetic

end NonLocalLib.Application.H3Fifth
