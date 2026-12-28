module

public import NonLocalLib.Application.H3FifthIntegralLimit

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Conditional expectations for independent random observation times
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

def conditional (P : Measure Ω) (Z : Ω → D → E) (φ : E → ℝ) (d : D) :=
  ∫ ω, φ (Z ω d) ∂P

def sample (Z : Ω → D → E) (Y : G → D) (p : Ω × G) := Z p.1 (Y p.2)

def UniformInProbability (P : Measure Ω) (X : ℕ → Ω → D → E) :=
  ∀ ε > 0, ∀ η : ℝ≥0∞, 0 < η → ∃ δ > 0,
    ∀ᶠ n in atTop, ∀ x y : D, dist x y < δ →
      P {ω | ε < dist (X n ω x) (X n ω y)} < η

omit [BorelSpace E] [SecondCountableTopology D] [ProperSpace D]
    [BorelSpace D] [NormedAddCommGroup D] [NormedAddCommGroup E] in
theorem measurable_conditional {Z : Ω → D → E}
    (hm : Measurable (uncurry Z)) (hf : Measurable φ) :
    Measurable (conditional P Z φ) :=
  ((hf.comp hm).stronglyMeasurable.integral_prod_left' (μ := P)).measurable

omit [BorelSpace E] [SecondCountableTopology D] [ProperSpace D]
    [BorelSpace D] [NormedAddCommGroup D] [NormedAddCommGroup E] in
theorem measurable_sample {Z : Ω → D → E} {Y : G → D}
    (hm : Measurable (uncurry Z)) (hy : Measurable Y) :
    Measurable (sample Z Y) :=
  hm.comp (measurable_fst.prodMk (hy.comp measurable_snd))

omit [BorelSpace E] [SecondCountableTopology D] [ProperSpace D]
    [BorelSpace D] [NormedAddCommGroup D] [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableSpace D] in
theorem conditional_bound (Z : Ω → D → E) (hb : ∀ x, ‖φ x‖ ≤ C) (d : D) :
    ‖conditional P Z φ d‖ ≤ C := by
  refine (norm_integral_le_of_norm_le (integrable_const C)
    (Eventually.of_forall fun ω => hb (Z ω d))).trans_eq ?_
  simp

omit [BorelSpace E] [SecondCountableTopology D] [ProperSpace D]
    [BorelSpace D] [NormedAddCommGroup D] [NormedAddCommGroup E] in
theorem sample_integral {Z : Ω → D → E} {Y : G → D}
    (hm : Measurable (uncurry Z)) (hy : Measurable Y)
    (hf : Measurable φ) (hb : ∀ x, ‖φ x‖ ≤ C) :
    (∫ p, φ (sample Z Y p) ∂P.prod R) = ∫ g, conditional P Z φ (Y g) ∂R := by
  have hi : Integrable (fun p => φ (sample Z Y p)) (P.prod R) :=
    bounded_integrable (hf.comp (measurable_sample hm hy)) (fun _ => hb _)
  exact integral_prod_symm _ hi

#print axioms sample_integral

end Payoff

end NonLocalLib.Application.H3Fifth
