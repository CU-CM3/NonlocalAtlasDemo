module

public import NonLocalLib.Kernel.BondModel

/-!
# P13 · Central constitutive laws and material-point volumes

Silling and Askari (2005), publisher excerpts for Constitutive modeling
and Numerical method. The force orientation follows the deformed bond.
-/

@[expose] public section

open NonLocalLib.Kernel.BondModel NonLocalLib.Kernel.Interaction
open scoped NNReal

noncomputable section

namespace NonLocalLib.Application.P13

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- claim: P13-result-2@1
/-- Constitutive modeling, opening paragraph, publisher excerpt. When
the scalar force depends solely on stretch, applying a linear isometry
to both displacement and reference leaves the scalar law invariant and
rotates the central force. Also proves reversal of a bond negates the
force. The zero direction at collapse is a convention. No failure
criterion or evolution is asserted. -/
theorem isotropy (f : ℝ → ℝ) (R : E ≃ₗᵢ[ℝ] E) (η ξ : E) :
    f (strain (R η) (R ξ)) = f (strain η ξ) ∧
    central f (R η) (R ξ) = R (central f η ξ) ∧
    central f (-η) (-ξ) = -central f η ξ :=
  ⟨congrArg f (strain_isometry R η ξ), central_isometry f R η ξ, central_skew f η ξ⟩

#print axioms isotropy

-- claim: P13-result-3@1
/-- Numerical method, opening paragraph and discretization of (1),
publisher excerpt. For nonnegative material volumes, integration against
the discrete measure equals the weighted neighbor sum. A uniform
perturbation of the sampled vector forces is amplified by at most the
sum of volumes. This exact atomic identity does not prove a continuum
quadrature rate, convergence of fractures or time-step stability. -/
theorem materialPoints {ι : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    [CompleteSpace E] (s : Finset ι) (p : ι → E) (V : ι → ℝ≥0)
    (q : E → E → E) (x : E) :
    net (nodalMeasure s p V) q x = ∑ i ∈ s, (V i : ℝ) • q x (p i) ∧
    ∀ (r : E → E → E) (δ : ℝ), (∀ i ∈ s, ‖q x (p i) - r x (p i)‖ ≤ δ) →
      ‖net (nodalMeasure s p V) q x - net (nodalMeasure s p V) r x‖ ≤
        (∑ i ∈ s, (V i : ℝ)) * δ :=
  ⟨nodal_net _ _ _ _ _, fun r _ h => nodal_perturbation s p V q r x h⟩

#print axioms materialPoints

end NonLocalLib.Application.P13
