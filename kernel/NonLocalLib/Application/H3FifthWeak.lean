module

public import NonLocalLib.Application.H3FifthWeakIntegrals

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · The transformed weak fractional kinetic equation with source at the origin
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

/-- Pair the distribution in (5.4) at the origin against a spatial test. -/
def injection (β : ℝ) (φ : X → ℂ) (t : ℝ) := (origin β t : ℂ)*φ 0

def KineticIdentity (μ : Measure X) (p u : ℝ → X → ℝ) (β s : ℝ) (φ : X → ℂ) :=
  LaplaceIntegrable s (observation μ φ u) ∧
  LaplaceIntegrable s (applied μ p φ u) ∧
  LaplaceIntegrable s (injection β φ) ∧
  ((s^β : ℝ):ℂ)*laplace s (observation μ φ u) =
    laplace s (applied μ p φ u) + laplace s (injection β φ)

omit [MeasurableSpace X] [MeasurableAdd₂ X] [MeasurableNeg X] in
theorem injection_wave (β s : ℝ) (k : X →+ ℝ) :
    (fun t => (exp (-s*t) : ℂ)*injection β (wave k) t) =
    (fun t => ((exp (-s*t)*origin β t : ℝ):ℂ)) := by
  funext t
  rw [injection,wave_zero,mul_one,Complex.ofReal_mul]

-- claim: H3-t5-1@1
/-- Journal pp. 636–637, (5.4) paired against a Fourier wave and
Laplace transformed in time. Formula (4.7), the convolution derivative
and the point source all occur explicitly. This uses the unit stable
scale of the proof on p. 637 and does not invert the transforms. -/
theorem Stable.weak_kinetic (h : Stable g β 1) (d : Densities μ p) (hs : 0 < s)
    (hk : Measurable k)
    (hp : ∀ r > 0, spectral μ (wave k) (p r) = Complex.exp (-z*r)) :
    KineticIdentity μ p (density g β p) β s (wave k) := by
  have m := wave_mode hk hp
  obtain ⟨hi,he⟩ := h.transformed_density d m hs
  obtain ⟨hj,hf⟩ := h.transformed_generator d m hs
  refine ⟨hi,hj,?_,?_⟩
  · rw [LaplaceIntegrable,injection_wave]
    exact (origin_integrable h.below hs).ofReal
  have he' := h.transformed hs (m.nonneg d)
  rw [Complex.ofReal_one,div_one] at he'
  have hw : laplace s (injection β (wave k)) =
      ((∫ t in Ioi (0:ℝ), exp (-s*t)*origin β t : ℝ):ℂ) := by
    rw [laplace,injection_wave,integral_complex_ofReal]
  rw [he,hf,hw]
  exact he'

namespace Stable
#print axioms weak_kinetic
end Stable

end Kinetic

end NonLocalLib.Application.H3Fifth
