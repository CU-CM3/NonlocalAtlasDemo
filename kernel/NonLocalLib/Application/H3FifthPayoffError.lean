module

public import NonLocalLib.Application.H3FifthLocalPayoff

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Comparing two bounded payoff integrals outside an exceptional event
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

theorem bounded_integrable {u : Ω → ℝ} (hu : Measurable u) (hb : ∀ ω, ‖u ω‖ ≤ C) :
    Integrable u P :=
  (integrable_const C).mono' hu.aestronglyMeasurable (Eventually.of_forall hb)

theorem exceptional {u v : Ω → ℝ} {B : Set Ω}
    (hu : Measurable u) (hv : Measurable v) (hb : ∀ ω, ‖u ω‖ ≤ C) (hc : ∀ ω, ‖v ω‖ ≤ C)
    (hB : MeasurableSet B) (he : 0 < ε) (h : ∀ ω ∉ B, dist (u ω) (v ω) ≤ ε) :
    dist (∫ ω, u ω ∂P) (∫ ω, v ω ∂P) ≤ ε + P.real B*(2*C) := by
  have hi := (integrable_const (2*C) (μ := P)).indicator hB
  have hh := (integrable_const ε (μ := P)).add hi
  rw [dist_eq_norm,← integral_sub (bounded_integrable hu hb) (bounded_integrable hv hc)]
  refine (norm_integral_le_of_norm_le hh ?_).trans_eq ?_
  · filter_upwards with ω
    rw [Pi.add_apply,← dist_eq_norm]
    by_cases hω : ω ∈ B
    · rw [indicator_of_mem hω]
      have hd := dist_le_norm_add_norm (u ω) (v ω)
      linarith [hb ω,hc ω]
    rw [indicator_of_notMem hω,add_zero]
    exact h ω hω
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) hi,integral_indicator_const _ hB,integral_const]
  simp [smul_eq_mul]

theorem small_event {δ : ℝ} (hc : 0 < C)
    (hδ : δ ≤ ε/(4*C)) : ε/2 + δ*(2*C) ≤ ε := by
  have hh := (le_div_iff₀ (show 0 < 4*C by positivity)).mp hδ
  linarith

#print axioms exceptional

end Payoff

end NonLocalLib.Application.H3Fifth
