module

public import NonLocalLib.Application.H3FifthConditional

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Equicontinuity of the integrated payoff follows from short increments
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
open Function
namespace Payoff
variable {D : Type*} [NormedAddCommGroup D] [MeasurableSpace D] [BorelSpace D]
    [SecondCountableTopology D] [ProperSpace D]
    {F : ℕ → D → ℝ} {f : D → ℝ} {C : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {G H : Type*} [MeasurableSpace G] [MeasurableSpace H]
    {R : Measure G} {L : Measure H} [IsProbabilityMeasure R] [IsProbabilityMeasure L]
    {X : ℕ → Ω → D → E} {A : W → D → E} {Y : ℕ → G → D} {Z : H → D} {φ : E → ℝ}

omit [SecondCountableTopology D] [ProperSpace D] [BorelSpace D] in
theorem UniformInProbability.even [SecondCountableTopology E] (h : UniformInProbability P X)
    (hm : ∀ n, Measurable (uncurry (X n))) (hc : 0 < C) (hb : ∀ x, ‖φ x‖ ≤ C)
    (hf : UniformContinuous φ) : EvenTail (fun n => conditional P (X n) φ) := by
  intro ε he
  obtain ⟨a,ha,hf'⟩ := Metric.uniformContinuous_iff.mp hf (ε/2) (half_pos he)
  let η := ε/(4*C)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨δ,hδ,hh⟩ := h _ (half_pos ha) _ (ENNReal.ofReal_pos.mpr hη)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hh] with n hn
  intro x y hxy
  have hx : Measurable (fun ω => X n ω x) := (hm n).comp (measurable_id.prodMk measurable_const)
  have hy : Measurable (fun ω => X n ω y) := (hm n).comp (measurable_id.prodMk measurable_const)
  let B := {ω | a/2 < dist (X n ω x) (X n ω y)}
  have hB : MeasurableSet B := measurableSet_lt measurable_const (hx.dist hy)
  have hP : P.real B ≤ η := by
    have hv := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hn x y hxy).le
    rwa [ENNReal.toReal_ofReal hη.le] at hv
  refine (exceptional (P := P) (hf.continuous.measurable.comp hx)
    (hf.continuous.measurable.comp hy) (fun _ => hb _) (fun _ => hb _)
      hB (half_pos he) ?_).trans (small_event hc hP)
  intro ω hω
  exact (hf' ((le_of_not_gt (show ¬ a/2 < dist (X n ω x) (X n ω y) from hω)).trans_lt
    (half_lt_self ha))).le

#print axioms UniformInProbability.even

end Payoff

end NonLocalLib.Application.H3Fifth
