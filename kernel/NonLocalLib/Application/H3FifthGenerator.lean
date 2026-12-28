module

public import NonLocalLib.Application.H3FifthConvolution

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · The infinitesimal generator from the right-hand derivative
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

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {p : ℝ → X → ℝ} {φ : X → ℂ}
variable [AddCommGroup X] [MeasurableAdd₂ X] [MeasurableNeg X] [μ.IsAddRightInvariant]
    {k : X →+ ℝ} {f : X → ℝ}

/-- On a fixed test, pair the forward semigroup with the test and
insert the identity operator at operational time zero. -/
def paired (μ : Measure X) (p : ℝ → X → ℝ) (φ : X → ℂ) (f : X → ℝ) (r : ℝ) : ℂ :=
  if r = 0 then spectral μ φ f else spectral μ φ (forward μ p f r)

/-- Weak infinitesimal generator on one test. Existence of the derivative
is proved separately to avoid using a default value. -/
def generator (μ : Measure X) (p : ℝ → X → ℝ) (φ : X → ℂ) (f : X → ℝ) :=
  derivWithin (paired μ p φ f) (Ici 0) 0

theorem exp_factor_derivative (z w : ℂ) :
    HasDerivAt (fun r : ℝ => Complex.exp (-z*r)*w) (-z*w) 0 := by
  simpa using ((((hasDerivAt_id' (0:ℝ)).ofReal_comp.const_mul (-z)).cexp).mul_const w)

-- claim: H3-t5-1@1
/-- Journal p. 636 and Theorem 5.1. Derive the weak generator by
differentiating the Fourier pairing of the actual spatial convolution
semigroup at time zero. The forward action is by translation of f
by minus the increment, as in the printed theorem. -/
theorem Mode.generator_derivative (m : Mode μ p (wave k) z) (d : Densities μ p)
    (hf : Measurable f) (hj : Integrable f μ) :
    HasDerivWithinAt (paired μ p (wave k) f) (-z*spectral μ (wave k) f) (Ici 0) 0 := by
  refine (exp_factor_derivative _ _).hasDerivWithinAt.congr ?_ ?_
  · intro r hr
    rcases eq_or_lt_of_le (show 0 ≤ r from hr) with rfl|hp
    · simp [paired]
    simp only [paired,hp.ne',↓reduceIte,m.forward_identity d hf hj hp]
  simp [paired]

namespace Mode
#print axioms generator_derivative
end Mode

theorem Mode.generator (m : Mode μ p (wave k) z) (d : Densities μ p)
    (hf : Measurable f) (hj : Integrable f μ) :
    generator μ p (wave k) f = -z*spectral μ (wave k) f :=
  (m.generator_derivative d hf hj).derivWithin (uniqueDiffWithinAt_Ici _)

end Kinetic

end NonLocalLib.Application.H3Fifth
