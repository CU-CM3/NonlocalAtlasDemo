module

public import NonLocalLib.Application.H3DensityClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# H3 · Using the same motion as in the path limit

The Section 2 operator scaling and the independent increments in
Theorem 4.2 imply every spatial semigroup input used to test (5.4).
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Resolvent

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Application.H3Fifth Kinetic
open Real Function ProbabilityTheory ShiftResolvent
open IndependentLimits Jump

variable {Ω W E : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {A : Ω → ℝ → E} {U : W → ℝ → ℝ} {μ : Measure E} {p : ℝ → E → ℝ}
    {φ : E → ℂ} {g : ℝ → ℝ} {β κ s t r a : ℝ}

variable {G : Type*} [MeasurableSpace G] {R : Measure G} [IsProbabilityMeasure R]
    [NormedSpace ℝ E] [SecondCountableTopology (E →L[ℝ] E)] {Y : ℕ → G → E}
    {B : ℝ → E ≃L[ℝ] E} {K : ℝ → E →L[ℝ] E}

omit [SecondCountableTopology E] [SecondCountableTopology (E →L[ℝ] E)] in
theorem same_motion (p : Attraction R P Y B K A) (hi : Free P A) : Increments P A := by
  refine ⟨p.paths,p.eval,p.start,?_,?_⟩
  · intro t r hr ht
    have h₁ := p.law (t-r) t (sub_nonneg.mpr ht) (sub_lt_self _ hr)
    have h₂ := p.law 0 r le_rfl hr
    rw [sub_sub_cancel] at h₁
    rw [sub_zero] at h₂
    apply (h₁.trans h₂.symm).map_eq.trans
    apply Measure.map_congr
    filter_upwards [p.start] with ω hw
    rw [hw,sub_zero]
  intro t ht r hr
  have h := hi Unit t (t+r) ht.le (lt_add_of_pos_right t hr)
    (fun _ => t) (fun _ => ⟨ht.le,le_rfl⟩)
  exact h.comp (measurable_pi_apply ()) measurable_id

#print axioms same_motion

end NonLocalLib.Application.H3.Resolvent
