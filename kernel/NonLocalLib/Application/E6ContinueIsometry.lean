module

public import NonLocalLib.Application.E6ContinueFourierCore
public import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Isometry of the two homogeneous Sobolev completions

Both embeddings start with the same real test space. The isometry
agrees with the fractional Fourier multiplier there, by construction.
It preserves the inner product on the entire completed spaces.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Spectral
open E6Conservation E12Energy Module FourierTransform
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {σ c r : ℝ} {φ ψ : E → ℝ} {ξ z : E}

variable [Nontrivial E]

abbrev JumpSpace (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (σ : ℝ) := (Density.core (bond E σ)).topologicalClosure

/-- Homogeneous Sobolev space of order σ/2, the completion of C∞₀
in the norm of the weighted Fourier transform in Definition 3.1. -/
abbrev Sobolev (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (hσ : σ ∈ Ioo (0:ℝ) 2) := (LinearMap.range (fourierMap E hσ)).topologicalClosure

section Restrict
variable {D X : Type*} [AddCommGroup D] [Module ℝ D] [NormedAddCommGroup X]
    [NormedSpace ℝ X] (T : D →ₗ[ℝ] X) {A : Submodule ℝ X}

theorem close_range (ha : LinearMap.range T = A)
    (h : ∀ d, T d ∈ A.topologicalClosure) :
    DenseRange (T.codRestrict A.topologicalClosure h) := by
  subst A
  exact dense_image T

end Restrict

def jumpTest (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (hσ : σ ∈ Ioo (0:ℝ) 2) : tests E →ₗ[ℝ] JumpSpace E σ :=
  (spatial E hσ).codRestrict _ (fun f => Submodule.le_topologicalClosure _
    (Submodule.subset_span ⟨f.val,f.property.1,f.property.2,difference_lift hσ f⟩))

theorem dense_jump (hσ : σ ∈ Ioo (0:ℝ) 2) : DenseRange (jumpTest E hσ) :=
  close_range (spatial E hσ) (spatial_range hσ) _

def bridge (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (hσ : σ ∈ Ioo (0:ℝ) 2) : JumpSpace E σ ≃ₗᵢ[ℝ] Sobolev E hσ :=
  (LinearEquiv.refl ℝ (tests E)).extendOfIsometry
    (jumpTest E hσ) (intoClosure (fourierMap E hσ))
    (dense_jump hσ) (dense_image (fourierMap E hσ)) (calibration hσ)

theorem on_test (hσ : σ ∈ Ioo (0:ℝ) 2) (f : tests E) :
    bridge E hσ (jumpTest E hσ f) = intoClosure (fourierMap E hσ) f :=
  (LinearEquiv.refl ℝ (tests E)).extendOfIsometry_eq
    (jumpTest E hσ) (intoClosure (fourierMap E hσ))
    (dense_jump hσ) (dense_image (fourierMap E hσ)) (calibration hσ) f

theorem multiplier (hσ : σ ∈ Ioo (0:ℝ) 2) (f : tests E) :
    ⇑(bridge E hσ (jumpTest E hσ f)).val =ᵐ[volume] weighted σ f.val := by
  rw [on_test]
  exact (weighted_mem hσ f).coeFn_toLp

theorem bilinear (hσ : σ ∈ Ioo (0:ℝ) 2) (P Q : JumpSpace E σ) :
    ⟪bridge E hσ P,bridge E hσ Q⟫ = ⟪P.val,Q.val⟫ :=
  (bridge E hσ).inner_map_map P Q

#print axioms multiplier
#print axioms bilinear

end Spectral

end NonLocalLib.Application.E6Continue
