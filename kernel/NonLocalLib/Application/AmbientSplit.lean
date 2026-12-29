module
public import NonLocalLib.Application.AmbientDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Split a distribution into two explicitly represented restrictions
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.BoundedTest
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.Slicing
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
  {U : Set X} {L K J : (X → ℝ) → ℝ} {σ τ ρ : SignedMeasure X}

variable {μ ν : Measure X} {J : Set X} {f g φ : X → ℝ}

theorem Represents.split (h : Represents U L σ) (hj : MeasurableSet J)
    (hf : Integrable f μ) (hg : Integrable g ν)
    (h₁ : σ.restrict Jᶜ = μ.withDensityᵥ f) (h₂ : σ.restrict J = ν.withDensityᵥ g)
    (hφ : TestOn U φ) :
    L φ = (∫ x, f x * φ x ∂μ) + ∫ x, g x * φ x ∂ν := by
  obtain ⟨_,m,rfl,hm⟩ := h
  let := m.pos_finite
  let := m.neg_finite
  rw [Charges.signed,VectorMeasure.restrict_sub,
    Measure.toSignedMeasure_restrict_eq_restrict_toSignedMeasure _ _ hj.compl,
    Measure.toSignedMeasure_restrict_eq_restrict_toSignedMeasure _ _ hj.compl] at h₁
  rw [Charges.signed,VectorMeasure.restrict_sub,
    Measure.toSignedMeasure_restrict_eq_restrict_toSignedMeasure _ _ hj,
    Measure.toSignedMeasure_restrict_eq_restrict_toSignedMeasure _ _ hj] at h₂
  have hi (ρ : Measure X) [IsFiniteMeasure ρ] : Integrable φ ρ :=
    hφ.diff.continuous.integrable_of_hasCompactSupport hφ.compact
  rw [hm φ hφ,← density_test hf h₁ hφ.diff.continuous hφ.compact,
    ← density_test hg h₂ hφ.diff.continuous hφ.compact]
  linarith [integral_add_compl hj (hi m.pos),integral_add_compl hj (hi m.neg)]

theorem Represents.density (h : Represents U L σ) (hf : Integrable f μ)
    (he : σ = μ.withDensityᵥ f) (hφ : TestOn U φ) :
    L φ = ∫ x, f x * φ x ∂μ := by
  obtain ⟨_,m,rfl,hm⟩ := h
  let := m.pos_finite
  let := m.neg_finite
  rw [hm φ hφ]
  exact density_test hf he hφ.diff.continuous hφ.compact

#print axioms Represents.split
#print axioms Represents.density

end NonLocalLib.Application.BoundedTest
